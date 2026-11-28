module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_9_gram232_run : box36653_9_gram212_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram212_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram212_right

private def box36653_9_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram212_right 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram232_left : Option (Grid 11) := box36653_9_gram232_leftRows.map Grid.ofRows
private theorem box36653_9_gram232_left_eq : splitChild? row36653Orientation.signs box36653_9_gram212_right 0 0 0 8 (72774703502950) false = box36653_9_gram232_left := by decide +kernel

private def box36653_9_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram212_right 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram232_right : Option (Grid 11) := box36653_9_gram232_rightRows.map Grid.ofRows
private theorem box36653_9_gram232_right_eq : splitChild? row36653Orientation.signs box36653_9_gram212_right 0 0 0 8 (72774703502950) true = box36653_9_gram232_right := by decide +kernel

private theorem box36653_9_gram233_run : box36653_9_gram232_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram232_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram232_left

private def box36653_9_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram232_left 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram233_left : Option (Grid 11) := box36653_9_gram233_leftRows.map Grid.ofRows
private theorem box36653_9_gram233_left_eq : splitChild? row36653Orientation.signs box36653_9_gram232_left 0 0 5 8 (-123071375937893) false = box36653_9_gram233_left := by decide +kernel

private def box36653_9_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram232_left 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram233_right : Option (Grid 11) := box36653_9_gram233_rightRows.map Grid.ofRows
private theorem box36653_9_gram233_right_eq : splitChild? row36653Orientation.signs box36653_9_gram232_left 0 0 5 8 (-123071375937893) true = box36653_9_gram233_right := by decide +kernel

private def box36653_9_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram233_left.bind (run row36653Orientation.signs 2 0x605265a8))).map Grid.toRows)
private def box36653_9_gram234_run0 : Option (Grid 11) := box36653_9_gram234_run0Rows.map Grid.ofRows
private theorem box36653_9_gram234_run0_eq : (box36653_9_gram233_left.bind (run row36653Orientation.signs 2 0x605265a8)) = box36653_9_gram234_run0 := by decide +kernel

private theorem box36653_9_gram234_run : box36653_9_gram233_left.bind (run row36653Orientation.signs 2 0x605265a8) = box36653_9_gram234_run0 :=
  box36653_9_gram234_run0_eq

private def box36653_9_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram234_run0 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram234_left : Option (Grid 11) := box36653_9_gram234_leftRows.map Grid.ofRows
private theorem box36653_9_gram234_left_eq : splitChild? row36653Orientation.signs box36653_9_gram234_run0 0 0 0 5 (185942216481569) false = box36653_9_gram234_left := by decide +kernel

private def box36653_9_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram234_run0 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram234_right : Option (Grid 11) := box36653_9_gram234_rightRows.map Grid.ofRows
private theorem box36653_9_gram234_right_eq : splitChild? row36653Orientation.signs box36653_9_gram234_run0 0 0 0 5 (185942216481569) true = box36653_9_gram234_right := by decide +kernel

private def box36653_9_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram234_left.bind (run row36653Orientation.signs 8 0x612064a8a6856184605240515480815021506520))).map Grid.toRows)
private def box36653_9_gram235_run0 : Option (Grid 11) := box36653_9_gram235_run0Rows.map Grid.ofRows
private theorem box36653_9_gram235_run0_eq : (box36653_9_gram234_left.bind (run row36653Orientation.signs 8 0x612064a8a6856184605240515480815021506520)) = box36653_9_gram235_run0 := by decide +kernel

private def box36653_9_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram235_run0.bind (run row36653Orientation.signs 2 0x612064a8))).map Grid.toRows)
private def box36653_9_gram235_run8 : Option (Grid 11) := box36653_9_gram235_run8Rows.map Grid.ofRows
private theorem box36653_9_gram235_run8_eq : (box36653_9_gram235_run0.bind (run row36653Orientation.signs 2 0x612064a8)) = box36653_9_gram235_run8 := by decide +kernel

private theorem box36653_9_gram235_run : box36653_9_gram234_left.bind (run row36653Orientation.signs 10 0x612064a8a6856184605240515480815021506520) = box36653_9_gram235_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x612064a8a6856184605240515480815021506520 box36653_9_gram235_run0_eq (box36653_9_gram235_run8_eq)

private def box36653_9_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram235_run8 0 0 0 8 (60200535394214) false).map Grid.toRows)
private def box36653_9_gram235_left : Option (Grid 11) := box36653_9_gram235_leftRows.map Grid.ofRows
private theorem box36653_9_gram235_left_eq : splitChild? row36653Orientation.signs box36653_9_gram235_run8 0 0 0 8 (60200535394214) false = box36653_9_gram235_left := by decide +kernel

private def box36653_9_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram235_run8 0 0 0 8 (60200535394214) true).map Grid.toRows)
private def box36653_9_gram235_right : Option (Grid 11) := box36653_9_gram235_rightRows.map Grid.ofRows
private theorem box36653_9_gram235_right_eq : splitChild? row36653Orientation.signs box36653_9_gram235_run8 0 0 0 8 (60200535394214) true = box36653_9_gram235_right := by decide +kernel

private def box36653_9_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram235_left.bind (run row36653Orientation.signs 8 0x108661848162605265106184643143806180318082508150))).map Grid.toRows)
private def box36653_9_gram236_run0 : Option (Grid 11) := box36653_9_gram236_run0Rows.map Grid.ofRows
private theorem box36653_9_gram236_run0_eq : (box36653_9_gram235_left.bind (run row36653Orientation.signs 8 0x108661848162605265106184643143806180318082508150)) = box36653_9_gram236_run0 := by decide +kernel

private def box36653_9_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram236_run0.bind (run row36653Orientation.signs 4 0x1086618481626052))).map Grid.toRows)
private def box36653_9_gram236_run8 : Option (Grid 11) := box36653_9_gram236_run8Rows.map Grid.ofRows
private theorem box36653_9_gram236_run8_eq : (box36653_9_gram236_run0.bind (run row36653Orientation.signs 4 0x1086618481626052)) = box36653_9_gram236_run8 := by decide +kernel

private theorem box36653_9_gram236_run : box36653_9_gram235_left.bind (run row36653Orientation.signs 12 0x108661848162605265106184643143806180318082508150) = box36653_9_gram236_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x108661848162605265106184643143806180318082508150 box36653_9_gram236_run0_eq (box36653_9_gram236_run8_eq)

def box36653_9_gram236 : Tree 11 := .close 12 0x108661848162605265106184643143806180318082508150
private theorem box36653_9_gram236_checked : box36653_9_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram235_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram236_run (by decide +kernel)

private def box36653_9_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram235_right.bind (run row36653Orientation.signs 8 0x50424251405154104286408664a2405242104286a285408540516431548043803180825081508210))).map Grid.toRows)
private def box36653_9_gram237_run0 : Option (Grid 11) := box36653_9_gram237_run0Rows.map Grid.ofRows
private theorem box36653_9_gram237_run0_eq : (box36653_9_gram235_right.bind (run row36653Orientation.signs 8 0x50424251405154104286408664a2405242104286a285408540516431548043803180825081508210)) = box36653_9_gram237_run0 := by decide +kernel

private def box36653_9_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram237_run0.bind (run row36653Orientation.signs 8 0x50424251405154104286408664a2405242104286a2854085))).map Grid.toRows)
private def box36653_9_gram237_run8 : Option (Grid 11) := box36653_9_gram237_run8Rows.map Grid.ofRows
private theorem box36653_9_gram237_run8_eq : (box36653_9_gram237_run0.bind (run row36653Orientation.signs 8 0x50424251405154104286408664a2405242104286a2854085)) = box36653_9_gram237_run8 := by decide +kernel

private def box36653_9_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram237_run8.bind (run row36653Orientation.signs 4 0x5042425140515410))).map Grid.toRows)
private def box36653_9_gram237_run16 : Option (Grid 11) := box36653_9_gram237_run16Rows.map Grid.ofRows
private theorem box36653_9_gram237_run16_eq : (box36653_9_gram237_run8.bind (run row36653Orientation.signs 4 0x5042425140515410)) = box36653_9_gram237_run16 := by decide +kernel

private theorem box36653_9_gram237_run : box36653_9_gram235_right.bind (run row36653Orientation.signs 20 0x50424251405154104286408664a2405242104286a285408540516431548043803180825081508210) = box36653_9_gram237_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x50424251405154104286408664a2405242104286a285408540516431548043803180825081508210 box36653_9_gram237_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x50424251405154104286408664a2405242104286a2854085 box36653_9_gram237_run8_eq (box36653_9_gram237_run16_eq))

def box36653_9_gram237 : Tree 11 := .close 20 0x50424251405154104286408664a2405242104286a285408540516431548043803180825081508210
private theorem box36653_9_gram237_checked : box36653_9_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram235_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram237_run (by decide +kernel)

def box36653_9_gram235 : Tree 11 := .split 10 0x612064a8a6856184605240515480815021506520 0 8 (60200535394214) box36653_9_gram236 box36653_9_gram237
private theorem box36653_9_gram235_checked : box36653_9_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram234_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram235_run box36653_9_gram235_left_eq box36653_9_gram235_right_eq box36653_9_gram236_checked box36653_9_gram237_checked

private def box36653_9_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram234_right.bind (run row36653Orientation.signs 8 0x53a860524051548065205320a35460524051548053a8a354405154804380326065205320405154806052405154803210a386a6854085405154803180815021506520))).map Grid.toRows)
private def box36653_9_gram238_run0 : Option (Grid 11) := box36653_9_gram238_run0Rows.map Grid.ofRows
private theorem box36653_9_gram238_run0_eq : (box36653_9_gram234_right.bind (run row36653Orientation.signs 8 0x53a860524051548065205320a35460524051548053a8a354405154804380326065205320405154806052405154803210a386a6854085405154803180815021506520)) = box36653_9_gram238_run0 := by decide +kernel

private def box36653_9_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram238_run0.bind (run row36653Orientation.signs 8 0x53a860524051548065205320a35460524051548053a8a354405154804380326065205320405154806052405154803210a386))).map Grid.toRows)
private def box36653_9_gram238_run8 : Option (Grid 11) := box36653_9_gram238_run8Rows.map Grid.ofRows
private theorem box36653_9_gram238_run8_eq : (box36653_9_gram238_run0.bind (run row36653Orientation.signs 8 0x53a860524051548065205320a35460524051548053a8a354405154804380326065205320405154806052405154803210a386)) = box36653_9_gram238_run8 := by decide +kernel

private def box36653_9_gram238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram238_run8.bind (run row36653Orientation.signs 8 0x53a860524051548065205320a35460524051548053a8a35440515480438032606520))).map Grid.toRows)
private def box36653_9_gram238_run16 : Option (Grid 11) := box36653_9_gram238_run16Rows.map Grid.ofRows
private theorem box36653_9_gram238_run16_eq : (box36653_9_gram238_run8.bind (run row36653Orientation.signs 8 0x53a860524051548065205320a35460524051548053a8a35440515480438032606520)) = box36653_9_gram238_run16 := by decide +kernel

private def box36653_9_gram238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram238_run16.bind (run row36653Orientation.signs 8 0x53a860524051548065205320a35460524051))).map Grid.toRows)
private def box36653_9_gram238_run24 : Option (Grid 11) := box36653_9_gram238_run24Rows.map Grid.ofRows
private theorem box36653_9_gram238_run24_eq : (box36653_9_gram238_run16.bind (run row36653Orientation.signs 8 0x53a860524051548065205320a35460524051)) = box36653_9_gram238_run24 := by decide +kernel

private def box36653_9_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram238_run24.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_9_gram238_run32 : Option (Grid 11) := box36653_9_gram238_run32Rows.map Grid.ofRows
private theorem box36653_9_gram238_run32_eq : (box36653_9_gram238_run24.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_9_gram238_run32 := by decide +kernel

private theorem box36653_9_gram238_run : box36653_9_gram234_right.bind (run row36653Orientation.signs 33 0x53a860524051548065205320a35460524051548053a8a354405154804380326065205320405154806052405154803210a386a6854085405154803180815021506520) = box36653_9_gram238_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x53a860524051548065205320a35460524051548053a8a354405154804380326065205320405154806052405154803210a386a6854085405154803180815021506520 box36653_9_gram238_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x53a860524051548065205320a35460524051548053a8a354405154804380326065205320405154806052405154803210a386 box36653_9_gram238_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x53a860524051548065205320a35460524051548053a8a35440515480438032606520 box36653_9_gram238_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x53a860524051548065205320a35460524051 box36653_9_gram238_run24_eq (box36653_9_gram238_run32_eq))))

private def box36653_9_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram238_run32 0 0 0 8 (60200535394214) false).map Grid.toRows)
private def box36653_9_gram238_left : Option (Grid 11) := box36653_9_gram238_leftRows.map Grid.ofRows
private theorem box36653_9_gram238_left_eq : splitChild? row36653Orientation.signs box36653_9_gram238_run32 0 0 0 8 (60200535394214) false = box36653_9_gram238_left := by decide +kernel

private def box36653_9_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram238_run32 0 0 0 8 (60200535394214) true).map Grid.toRows)
private def box36653_9_gram238_right : Option (Grid 11) := box36653_9_gram238_rightRows.map Grid.ofRows
private theorem box36653_9_gram238_right_eq : splitChild? row36653Orientation.signs box36653_9_gram238_run32 0 0 0 8 (60200535394214) true = box36653_9_gram238_right := by decide +kernel

private def box36653_9_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram238_left.bind (run row36653Orientation.signs 8 0x6543654242516480438065205410531053a8428640866084a354645354804380318082508210))).map Grid.toRows)
private def box36653_9_gram239_run0 : Option (Grid 11) := box36653_9_gram239_run0Rows.map Grid.ofRows
private theorem box36653_9_gram239_run0_eq : (box36653_9_gram238_left.bind (run row36653Orientation.signs 8 0x6543654242516480438065205410531053a8428640866084a354645354804380318082508210)) = box36653_9_gram239_run0 := by decide +kernel

private def box36653_9_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram239_run0.bind (run row36653Orientation.signs 8 0x6543654242516480438065205410531053a842864086))).map Grid.toRows)
private def box36653_9_gram239_run8 : Option (Grid 11) := box36653_9_gram239_run8Rows.map Grid.ofRows
private theorem box36653_9_gram239_run8_eq : (box36653_9_gram239_run0.bind (run row36653Orientation.signs 8 0x6543654242516480438065205410531053a842864086)) = box36653_9_gram239_run8 := by decide +kernel

private def box36653_9_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram239_run8.bind (run row36653Orientation.signs 3 0x654365424251))).map Grid.toRows)
private def box36653_9_gram239_run16 : Option (Grid 11) := box36653_9_gram239_run16Rows.map Grid.ofRows
private theorem box36653_9_gram239_run16_eq : (box36653_9_gram239_run8.bind (run row36653Orientation.signs 3 0x654365424251)) = box36653_9_gram239_run16 := by decide +kernel

private theorem box36653_9_gram239_run : box36653_9_gram238_left.bind (run row36653Orientation.signs 19 0x6543654242516480438065205410531053a8428640866084a354645354804380318082508210) = box36653_9_gram239_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6543654242516480438065205410531053a8428640866084a354645354804380318082508210 box36653_9_gram239_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x6543654242516480438065205410531053a842864086 box36653_9_gram239_run8_eq (box36653_9_gram239_run16_eq))

def box36653_9_gram239 : Tree 11 := .close 19 0x6543654242516480438065205410531053a8428640866084a354645354804380318082508210
private theorem box36653_9_gram239_checked : box36653_9_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram238_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram239_run (by decide +kernel)

private def box36653_9_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram238_right.bind (run row36653Orientation.signs 8 0x54205410421042a642864086a685a2856453a6436543405154804380825065208210))).map Grid.toRows)
private def box36653_9_gram240_run0 : Option (Grid 11) := box36653_9_gram240_run0Rows.map Grid.ofRows
private theorem box36653_9_gram240_run0_eq : (box36653_9_gram238_right.bind (run row36653Orientation.signs 8 0x54205410421042a642864086a685a2856453a6436543405154804380825065208210)) = box36653_9_gram240_run0 := by decide +kernel

private def box36653_9_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram240_run0.bind (run row36653Orientation.signs 8 0x54205410421042a642864086a685a2856453))).map Grid.toRows)
private def box36653_9_gram240_run8 : Option (Grid 11) := box36653_9_gram240_run8Rows.map Grid.ofRows
private theorem box36653_9_gram240_run8_eq : (box36653_9_gram240_run0.bind (run row36653Orientation.signs 8 0x54205410421042a642864086a685a2856453)) = box36653_9_gram240_run8 := by decide +kernel

private def box36653_9_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram240_run8.bind (run row36653Orientation.signs 1 0x5420))).map Grid.toRows)
private def box36653_9_gram240_run16 : Option (Grid 11) := box36653_9_gram240_run16Rows.map Grid.ofRows
private theorem box36653_9_gram240_run16_eq : (box36653_9_gram240_run8.bind (run row36653Orientation.signs 1 0x5420)) = box36653_9_gram240_run16 := by decide +kernel

private theorem box36653_9_gram240_run : box36653_9_gram238_right.bind (run row36653Orientation.signs 17 0x54205410421042a642864086a685a2856453a6436543405154804380825065208210) = box36653_9_gram240_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x54205410421042a642864086a685a2856453a6436543405154804380825065208210 box36653_9_gram240_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x54205410421042a642864086a685a2856453 box36653_9_gram240_run8_eq (box36653_9_gram240_run16_eq))

def box36653_9_gram240 : Tree 11 := .close 17 0x54205410421042a642864086a685a2856453a6436543405154804380825065208210
private theorem box36653_9_gram240_checked : box36653_9_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram238_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram240_run (by decide +kernel)

def box36653_9_gram238 : Tree 11 := .split 33 0x53a860524051548065205320a35460524051548053a8a354405154804380326065205320405154806052405154803210a386a6854085405154803180815021506520 0 8 (60200535394214) box36653_9_gram239 box36653_9_gram240
private theorem box36653_9_gram238_checked : box36653_9_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram234_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram238_run box36653_9_gram238_left_eq box36653_9_gram238_right_eq box36653_9_gram239_checked box36653_9_gram240_checked

def box36653_9_gram234 : Tree 11 := .split 2 0x605265a8 0 5 (185942216481569) box36653_9_gram235 box36653_9_gram238
private theorem box36653_9_gram234_checked : box36653_9_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram233_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram234_run box36653_9_gram234_left_eq box36653_9_gram234_right_eq box36653_9_gram235_checked box36653_9_gram238_checked

private theorem box36653_9_gram241_run : box36653_9_gram233_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram233_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram233_right

private def box36653_9_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram233_right 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram241_left : Option (Grid 11) := box36653_9_gram241_leftRows.map Grid.ofRows
private theorem box36653_9_gram241_left_eq : splitChild? row36653Orientation.signs box36653_9_gram233_right 0 0 0 5 (185942216481569) false = box36653_9_gram241_left := by decide +kernel

private def box36653_9_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram233_right 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram241_right : Option (Grid 11) := box36653_9_gram241_rightRows.map Grid.ofRows
private theorem box36653_9_gram241_right_eq : splitChild? row36653Orientation.signs box36653_9_gram233_right 0 0 0 5 (185942216481569) true = box36653_9_gram241_right := by decide +kernel

private def box36653_9_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram241_left.bind (run row36653Orientation.signs 5 0x40515310318081502150))).map Grid.toRows)
private def box36653_9_gram242_run0 : Option (Grid 11) := box36653_9_gram242_run0Rows.map Grid.ofRows
private theorem box36653_9_gram242_run0_eq : (box36653_9_gram241_left.bind (run row36653Orientation.signs 5 0x40515310318081502150)) = box36653_9_gram242_run0 := by decide +kernel

private theorem box36653_9_gram242_run : box36653_9_gram241_left.bind (run row36653Orientation.signs 5 0x40515310318081502150) = box36653_9_gram242_run0 :=
  box36653_9_gram242_run0_eq

private def box36653_9_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram242_run0 0 0 0 8 (60200535394214) false).map Grid.toRows)
private def box36653_9_gram242_left : Option (Grid 11) := box36653_9_gram242_leftRows.map Grid.ofRows
private theorem box36653_9_gram242_left_eq : splitChild? row36653Orientation.signs box36653_9_gram242_run0 0 0 0 8 (60200535394214) false = box36653_9_gram242_left := by decide +kernel

private def box36653_9_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram242_run0 0 0 0 8 (60200535394214) true).map Grid.toRows)
private def box36653_9_gram242_right : Option (Grid 11) := box36653_9_gram242_rightRows.map Grid.ofRows
private theorem box36653_9_gram242_right_eq : splitChild? row36653Orientation.signs box36653_9_gram242_run0 0 0 0 8 (60200535394214) true = box36653_9_gram242_right := by decide +kernel

private def box36653_9_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram242_left.bind (run row36653Orientation.signs 8 0x4310408660a4a08364533162a052603232615480438061203210a386a685a2856184645365824081548053804380318082508150))).map Grid.toRows)
private def box36653_9_gram243_run0 : Option (Grid 11) := box36653_9_gram243_run0Rows.map Grid.ofRows
private theorem box36653_9_gram243_run0_eq : (box36653_9_gram242_left.bind (run row36653Orientation.signs 8 0x4310408660a4a08364533162a052603232615480438061203210a386a685a2856184645365824081548053804380318082508150)) = box36653_9_gram243_run0 := by decide +kernel

private def box36653_9_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram243_run0.bind (run row36653Orientation.signs 8 0x4310408660a4a08364533162a052603232615480438061203210a386a685a28561846453))).map Grid.toRows)
private def box36653_9_gram243_run8 : Option (Grid 11) := box36653_9_gram243_run8Rows.map Grid.ofRows
private theorem box36653_9_gram243_run8_eq : (box36653_9_gram243_run0.bind (run row36653Orientation.signs 8 0x4310408660a4a08364533162a052603232615480438061203210a386a685a28561846453)) = box36653_9_gram243_run8 := by decide +kernel

private def box36653_9_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram243_run8.bind (run row36653Orientation.signs 8 0x4310408660a4a08364533162a052603232615480))).map Grid.toRows)
private def box36653_9_gram243_run16 : Option (Grid 11) := box36653_9_gram243_run16Rows.map Grid.ofRows
private theorem box36653_9_gram243_run16_eq : (box36653_9_gram243_run8.bind (run row36653Orientation.signs 8 0x4310408660a4a08364533162a052603232615480)) = box36653_9_gram243_run16 := by decide +kernel

private def box36653_9_gram243_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram243_run16.bind (run row36653Orientation.signs 2 0x43104086))).map Grid.toRows)
private def box36653_9_gram243_run24 : Option (Grid 11) := box36653_9_gram243_run24Rows.map Grid.ofRows
private theorem box36653_9_gram243_run24_eq : (box36653_9_gram243_run16.bind (run row36653Orientation.signs 2 0x43104086)) = box36653_9_gram243_run24 := by decide +kernel

private theorem box36653_9_gram243_run : box36653_9_gram242_left.bind (run row36653Orientation.signs 26 0x4310408660a4a08364533162a052603232615480438061203210a386a685a2856184645365824081548053804380318082508150) = box36653_9_gram243_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x4310408660a4a08364533162a052603232615480438061203210a386a685a2856184645365824081548053804380318082508150 box36653_9_gram243_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x4310408660a4a08364533162a052603232615480438061203210a386a685a28561846453 box36653_9_gram243_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x4310408660a4a08364533162a052603232615480 box36653_9_gram243_run16_eq (box36653_9_gram243_run24_eq)))

def box36653_9_gram243 : Tree 11 := .close 26 0x4310408660a4a08364533162a052603232615480438061203210a386a685a2856184645365824081548053804380318082508150
private theorem box36653_9_gram243_checked : box36653_9_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram242_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram243_run (by decide +kernel)

private def box36653_9_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram242_right.bind (run row36653Orientation.signs 8 0x52102186618482638162613232616431612061846032326164314380612032106184645365824051548053804380318082508150))).map Grid.toRows)
private def box36653_9_gram244_run0 : Option (Grid 11) := box36653_9_gram244_run0Rows.map Grid.ofRows
private theorem box36653_9_gram244_run0_eq : (box36653_9_gram242_right.bind (run row36653Orientation.signs 8 0x52102186618482638162613232616431612061846032326164314380612032106184645365824051548053804380318082508150)) = box36653_9_gram244_run0 := by decide +kernel

private def box36653_9_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram244_run0.bind (run row36653Orientation.signs 8 0x521021866184826381626132326164316120618460323261643143806120321061846453))).map Grid.toRows)
private def box36653_9_gram244_run8 : Option (Grid 11) := box36653_9_gram244_run8Rows.map Grid.ofRows
private theorem box36653_9_gram244_run8_eq : (box36653_9_gram244_run0.bind (run row36653Orientation.signs 8 0x521021866184826381626132326164316120618460323261643143806120321061846453)) = box36653_9_gram244_run8 := by decide +kernel

private def box36653_9_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram244_run8.bind (run row36653Orientation.signs 8 0x5210218661848263816261323261643161206184))).map Grid.toRows)
private def box36653_9_gram244_run16 : Option (Grid 11) := box36653_9_gram244_run16Rows.map Grid.ofRows
private theorem box36653_9_gram244_run16_eq : (box36653_9_gram244_run8.bind (run row36653Orientation.signs 8 0x5210218661848263816261323261643161206184)) = box36653_9_gram244_run16 := by decide +kernel

private def box36653_9_gram244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram244_run16.bind (run row36653Orientation.signs 2 0x52102186))).map Grid.toRows)
private def box36653_9_gram244_run24 : Option (Grid 11) := box36653_9_gram244_run24Rows.map Grid.ofRows
private theorem box36653_9_gram244_run24_eq : (box36653_9_gram244_run16.bind (run row36653Orientation.signs 2 0x52102186)) = box36653_9_gram244_run24 := by decide +kernel

private theorem box36653_9_gram244_run : box36653_9_gram242_right.bind (run row36653Orientation.signs 26 0x52102186618482638162613232616431612061846032326164314380612032106184645365824051548053804380318082508150) = box36653_9_gram244_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x52102186618482638162613232616431612061846032326164314380612032106184645365824051548053804380318082508150 box36653_9_gram244_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x521021866184826381626132326164316120618460323261643143806120321061846453 box36653_9_gram244_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x5210218661848263816261323261643161206184 box36653_9_gram244_run16_eq (box36653_9_gram244_run24_eq)))

def box36653_9_gram244 : Tree 11 := .close 26 0x52102186618482638162613232616431612061846032326164314380612032106184645365824051548053804380318082508150
private theorem box36653_9_gram244_checked : box36653_9_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram242_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram244_run (by decide +kernel)

def box36653_9_gram242 : Tree 11 := .split 5 0x40515310318081502150 0 8 (60200535394214) box36653_9_gram243 box36653_9_gram244
private theorem box36653_9_gram242_checked : box36653_9_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram241_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram242_run box36653_9_gram242_left_eq box36653_9_gram242_right_eq box36653_9_gram243_checked box36653_9_gram244_checked

private def box36653_9_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram241_right.bind (run row36653Orientation.signs 4 0x4051548021506520))).map Grid.toRows)
private def box36653_9_gram245_run0 : Option (Grid 11) := box36653_9_gram245_run0Rows.map Grid.ofRows
private theorem box36653_9_gram245_run0_eq : (box36653_9_gram241_right.bind (run row36653Orientation.signs 4 0x4051548021506520)) = box36653_9_gram245_run0 := by decide +kernel

private theorem box36653_9_gram245_run : box36653_9_gram241_right.bind (run row36653Orientation.signs 4 0x4051548021506520) = box36653_9_gram245_run0 :=
  box36653_9_gram245_run0_eq

private def box36653_9_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram245_run0 0 0 0 8 (60200535394214) false).map Grid.toRows)
private def box36653_9_gram245_left : Option (Grid 11) := box36653_9_gram245_leftRows.map Grid.ofRows
private theorem box36653_9_gram245_left_eq : splitChild? row36653Orientation.signs box36653_9_gram245_run0 0 0 0 8 (60200535394214) false = box36653_9_gram245_left := by decide +kernel

private def box36653_9_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram245_run0 0 0 0 8 (60200535394214) true).map Grid.toRows)
private def box36653_9_gram245_right : Option (Grid 11) := box36653_9_gram245_rightRows.map Grid.ofRows
private theorem box36653_9_gram245_right_eq : splitChild? row36653Orientation.signs box36653_9_gram245_run0 0 0 0 8 (60200535394214) true = box36653_9_gram245_right := by decide +kernel

private def box36653_9_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram245_left.bind (run row36653Orientation.signs 8 0x318081603160612061848162603232616431612031206184816260323261643161206184603232616431438061206184645360324051548053804380531032106582405154803280318082508150))).map Grid.toRows)
private def box36653_9_gram246_run0 : Option (Grid 11) := box36653_9_gram246_run0Rows.map Grid.ofRows
private theorem box36653_9_gram246_run0_eq : (box36653_9_gram245_left.bind (run row36653Orientation.signs 8 0x318081603160612061848162603232616431612031206184816260323261643161206184603232616431438061206184645360324051548053804380531032106582405154803280318082508150)) = box36653_9_gram246_run0 := by decide +kernel

private def box36653_9_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram246_run0.bind (run row36653Orientation.signs 8 0x3180816031606120618481626032326164316120312061848162603232616431612061846032326164314380612061846453603240515480538043805310))).map Grid.toRows)
private def box36653_9_gram246_run8 : Option (Grid 11) := box36653_9_gram246_run8Rows.map Grid.ofRows
private theorem box36653_9_gram246_run8_eq : (box36653_9_gram246_run0.bind (run row36653Orientation.signs 8 0x3180816031606120618481626032326164316120312061848162603232616431612061846032326164314380612061846453603240515480538043805310)) = box36653_9_gram246_run8 := by decide +kernel

private def box36653_9_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram246_run8.bind (run row36653Orientation.signs 8 0x31808160316061206184816260323261643161203120618481626032326164316120618460323261643143806120))).map Grid.toRows)
private def box36653_9_gram246_run16 : Option (Grid 11) := box36653_9_gram246_run16Rows.map Grid.ofRows
private theorem box36653_9_gram246_run16_eq : (box36653_9_gram246_run8.bind (run row36653Orientation.signs 8 0x31808160316061206184816260323261643161203120618481626032326164316120618460323261643143806120)) = box36653_9_gram246_run16 := by decide +kernel

private def box36653_9_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram246_run16.bind (run row36653Orientation.signs 8 0x318081603160612061848162603232616431612031206184816260323261))).map Grid.toRows)
private def box36653_9_gram246_run24 : Option (Grid 11) := box36653_9_gram246_run24Rows.map Grid.ofRows
private theorem box36653_9_gram246_run24_eq : (box36653_9_gram246_run16.bind (run row36653Orientation.signs 8 0x318081603160612061848162603232616431612031206184816260323261)) = box36653_9_gram246_run24 := by decide +kernel

private def box36653_9_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram246_run24.bind (run row36653Orientation.signs 7 0x3180816031606120618481626032))).map Grid.toRows)
private def box36653_9_gram246_run32 : Option (Grid 11) := box36653_9_gram246_run32Rows.map Grid.ofRows
private theorem box36653_9_gram246_run32_eq : (box36653_9_gram246_run24.bind (run row36653Orientation.signs 7 0x3180816031606120618481626032)) = box36653_9_gram246_run32 := by decide +kernel

private theorem box36653_9_gram246_run : box36653_9_gram245_left.bind (run row36653Orientation.signs 39 0x318081603160612061848162603232616431612031206184816260323261643161206184603232616431438061206184645360324051548053804380531032106582405154803280318082508150) = box36653_9_gram246_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x318081603160612061848162603232616431612031206184816260323261643161206184603232616431438061206184645360324051548053804380531032106582405154803280318082508150 box36653_9_gram246_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x3180816031606120618481626032326164316120312061848162603232616431612061846032326164314380612061846453603240515480538043805310 box36653_9_gram246_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x31808160316061206184816260323261643161203120618481626032326164316120618460323261643143806120 box36653_9_gram246_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x318081603160612061848162603232616431612031206184816260323261 box36653_9_gram246_run24_eq (box36653_9_gram246_run32_eq))))

def box36653_9_gram246 : Tree 11 := .close 39 0x318081603160612061848162603232616431612031206184816260323261643161206184603232616431438061206184645360324051548053804380531032106582405154803280318082508150
private theorem box36653_9_gram246_checked : box36653_9_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram245_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram246_run (by decide +kernel)

private def box36653_9_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram245_right.bind (run row36653Orientation.signs 8 0x108381623162613232616321318032606120312061848162603232616431438032606120618460323261405164315480612061846453603240515480538043805310321040515480318082508150))).map Grid.toRows)
private def box36653_9_gram247_run0 : Option (Grid 11) := box36653_9_gram247_run0Rows.map Grid.ofRows
private theorem box36653_9_gram247_run0_eq : (box36653_9_gram245_right.bind (run row36653Orientation.signs 8 0x108381623162613232616321318032606120312061848162603232616431438032606120618460323261405164315480612061846453603240515480538043805310321040515480318082508150)) = box36653_9_gram247_run0 := by decide +kernel

private def box36653_9_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram247_run0.bind (run row36653Orientation.signs 8 0x1083816231626132326163213180326061203120618481626032326164314380326061206184603232614051643154806120618464536032405154805380))).map Grid.toRows)
private def box36653_9_gram247_run8 : Option (Grid 11) := box36653_9_gram247_run8Rows.map Grid.ofRows
private theorem box36653_9_gram247_run8_eq : (box36653_9_gram247_run0.bind (run row36653Orientation.signs 8 0x1083816231626132326163213180326061203120618481626032326164314380326061206184603232614051643154806120618464536032405154805380)) = box36653_9_gram247_run8 := by decide +kernel

private def box36653_9_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram247_run8.bind (run row36653Orientation.signs 8 0x10838162316261323261632131803260612031206184816260323261643143803260612061846032326140516431))).map Grid.toRows)
private def box36653_9_gram247_run16 : Option (Grid 11) := box36653_9_gram247_run16Rows.map Grid.ofRows
private theorem box36653_9_gram247_run16_eq : (box36653_9_gram247_run8.bind (run row36653Orientation.signs 8 0x10838162316261323261632131803260612031206184816260323261643143803260612061846032326140516431)) = box36653_9_gram247_run16 := by decide +kernel

private def box36653_9_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram247_run16.bind (run row36653Orientation.signs 8 0x108381623162613232616321318032606120312061848162603232616431))).map Grid.toRows)
private def box36653_9_gram247_run24 : Option (Grid 11) := box36653_9_gram247_run24Rows.map Grid.ofRows
private theorem box36653_9_gram247_run24_eq : (box36653_9_gram247_run16.bind (run row36653Orientation.signs 8 0x108381623162613232616321318032606120312061848162603232616431)) = box36653_9_gram247_run24 := by decide +kernel

private def box36653_9_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram247_run24.bind (run row36653Orientation.signs 7 0x1083816231626132326163213180))).map Grid.toRows)
private def box36653_9_gram247_run32 : Option (Grid 11) := box36653_9_gram247_run32Rows.map Grid.ofRows
private theorem box36653_9_gram247_run32_eq : (box36653_9_gram247_run24.bind (run row36653Orientation.signs 7 0x1083816231626132326163213180)) = box36653_9_gram247_run32 := by decide +kernel

private theorem box36653_9_gram247_run : box36653_9_gram245_right.bind (run row36653Orientation.signs 39 0x108381623162613232616321318032606120312061848162603232616431438032606120618460323261405164315480612061846453603240515480538043805310321040515480318082508150) = box36653_9_gram247_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x108381623162613232616321318032606120312061848162603232616431438032606120618460323261405164315480612061846453603240515480538043805310321040515480318082508150 box36653_9_gram247_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x1083816231626132326163213180326061203120618481626032326164314380326061206184603232614051643154806120618464536032405154805380 box36653_9_gram247_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x10838162316261323261632131803260612031206184816260323261643143803260612061846032326140516431 box36653_9_gram247_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x108381623162613232616321318032606120312061848162603232616431 box36653_9_gram247_run24_eq (box36653_9_gram247_run32_eq))))

def box36653_9_gram247 : Tree 11 := .close 39 0x108381623162613232616321318032606120312061848162603232616431438032606120618460323261405164315480612061846453603240515480538043805310321040515480318082508150
private theorem box36653_9_gram247_checked : box36653_9_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram245_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram247_run (by decide +kernel)

def box36653_9_gram245 : Tree 11 := .split 4 0x4051548021506520 0 8 (60200535394214) box36653_9_gram246 box36653_9_gram247
private theorem box36653_9_gram245_checked : box36653_9_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram241_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram245_run box36653_9_gram245_left_eq box36653_9_gram245_right_eq box36653_9_gram246_checked box36653_9_gram247_checked

def box36653_9_gram241 : Tree 11 := .split 0 0x0 0 5 (185942216481569) box36653_9_gram242 box36653_9_gram245
private theorem box36653_9_gram241_checked : box36653_9_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram233_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram241_run box36653_9_gram241_left_eq box36653_9_gram241_right_eq box36653_9_gram242_checked box36653_9_gram245_checked

def box36653_9_gram233 : Tree 11 := .split 0 0x0 5 8 (-123071375937893) box36653_9_gram234 box36653_9_gram241
private theorem box36653_9_gram233_checked : box36653_9_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram232_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram233_run box36653_9_gram233_left_eq box36653_9_gram233_right_eq box36653_9_gram234_checked box36653_9_gram241_checked

private theorem box36653_9_gram248_run : box36653_9_gram232_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram232_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram232_right

private def box36653_9_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram232_right 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram248_left : Option (Grid 11) := box36653_9_gram248_leftRows.map Grid.ofRows
private theorem box36653_9_gram248_left_eq : splitChild? row36653Orientation.signs box36653_9_gram232_right 0 0 5 8 (-123071375937893) false = box36653_9_gram248_left := by decide +kernel

private def box36653_9_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram232_right 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram248_right : Option (Grid 11) := box36653_9_gram248_rightRows.map Grid.ofRows
private theorem box36653_9_gram248_right_eq : splitChild? row36653Orientation.signs box36653_9_gram232_right 0 0 5 8 (-123071375937893) true = box36653_9_gram248_right := by decide +kernel

private def box36653_9_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram248_left.bind (run row36653Orientation.signs 8 0x4086608440636052405154806430652065a843a6a685a6436052405154804380652040856052405165805480))).map Grid.toRows)
private def box36653_9_gram249_run0 : Option (Grid 11) := box36653_9_gram249_run0Rows.map Grid.ofRows
private theorem box36653_9_gram249_run0_eq : (box36653_9_gram248_left.bind (run row36653Orientation.signs 8 0x4086608440636052405154806430652065a843a6a685a6436052405154804380652040856052405165805480)) = box36653_9_gram249_run0 := by decide +kernel

private def box36653_9_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram249_run0.bind (run row36653Orientation.signs 8 0x4086608440636052405154806430652065a843a6a685a64360524051))).map Grid.toRows)
private def box36653_9_gram249_run8 : Option (Grid 11) := box36653_9_gram249_run8Rows.map Grid.ofRows
private theorem box36653_9_gram249_run8_eq : (box36653_9_gram249_run0.bind (run row36653Orientation.signs 8 0x4086608440636052405154806430652065a843a6a685a64360524051)) = box36653_9_gram249_run8 := by decide +kernel

private def box36653_9_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram249_run8.bind (run row36653Orientation.signs 6 0x408660844063605240515480))).map Grid.toRows)
private def box36653_9_gram249_run16 : Option (Grid 11) := box36653_9_gram249_run16Rows.map Grid.ofRows
private theorem box36653_9_gram249_run16_eq : (box36653_9_gram249_run8.bind (run row36653Orientation.signs 6 0x408660844063605240515480)) = box36653_9_gram249_run16 := by decide +kernel

private theorem box36653_9_gram249_run : box36653_9_gram248_left.bind (run row36653Orientation.signs 22 0x4086608440636052405154806430652065a843a6a685a6436052405154804380652040856052405165805480) = box36653_9_gram249_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x4086608440636052405154806430652065a843a6a685a6436052405154804380652040856052405165805480 box36653_9_gram249_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x4086608440636052405154806430652065a843a6a685a64360524051 box36653_9_gram249_run8_eq (box36653_9_gram249_run16_eq))

def box36653_9_gram249 : Tree 11 := .close 22 0x4086608440636052405154806430652065a843a6a685a6436052405154804380652040856052405165805480
private theorem box36653_9_gram249_checked : box36653_9_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram248_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram249_run (by decide +kernel)

private theorem box36653_9_gram250_run : box36653_9_gram248_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram248_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram248_right

private def box36653_9_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram248_right 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram250_left : Option (Grid 11) := box36653_9_gram250_leftRows.map Grid.ofRows
private theorem box36653_9_gram250_left_eq : splitChild? row36653Orientation.signs box36653_9_gram248_right 0 0 0 5 (185942216481569) false = box36653_9_gram250_left := by decide +kernel

private def box36653_9_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram248_right 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram250_right : Option (Grid 11) := box36653_9_gram250_rightRows.map Grid.ofRows
private theorem box36653_9_gram250_right_eq : splitChild? row36653Orientation.signs box36653_9_gram248_right 0 0 0 5 (185942216481569) true = box36653_9_gram250_right := by decide +kernel

private def box36653_9_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram250_left.bind (run row36653Orientation.signs 8 0xa38443805320612031206032405154803210425140515480318081502150))).map Grid.toRows)
private def box36653_9_gram251_run0 : Option (Grid 11) := box36653_9_gram251_run0Rows.map Grid.ofRows
private theorem box36653_9_gram251_run0_eq : (box36653_9_gram250_left.bind (run row36653Orientation.signs 8 0xa38443805320612031206032405154803210425140515480318081502150)) = box36653_9_gram251_run0 := by decide +kernel

private def box36653_9_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram251_run0.bind (run row36653Orientation.signs 7 0xa384438053206120312060324051))).map Grid.toRows)
private def box36653_9_gram251_run8 : Option (Grid 11) := box36653_9_gram251_run8Rows.map Grid.ofRows
private theorem box36653_9_gram251_run8_eq : (box36653_9_gram251_run0.bind (run row36653Orientation.signs 7 0xa384438053206120312060324051)) = box36653_9_gram251_run8 := by decide +kernel

private theorem box36653_9_gram251_run : box36653_9_gram250_left.bind (run row36653Orientation.signs 15 0xa38443805320612031206032405154803210425140515480318081502150) = box36653_9_gram251_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa38443805320612031206032405154803210425140515480318081502150 box36653_9_gram251_run0_eq (box36653_9_gram251_run8_eq)

private def box36653_9_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram251_run8 0 0 0 8 (85348871611685) false).map Grid.toRows)
private def box36653_9_gram251_left : Option (Grid 11) := box36653_9_gram251_leftRows.map Grid.ofRows
private theorem box36653_9_gram251_left_eq : splitChild? row36653Orientation.signs box36653_9_gram251_run8 0 0 0 8 (85348871611685) false = box36653_9_gram251_left := by decide +kernel

private def box36653_9_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram251_run8 0 0 0 8 (85348871611685) true).map Grid.toRows)
private def box36653_9_gram251_right : Option (Grid 11) := box36653_9_gram251_rightRows.map Grid.ofRows
private theorem box36653_9_gram251_right_eq : splitChild? row36653Orientation.signs box36653_9_gram251_run8 0 0 0 8 (85348871611685) true = box36653_9_gram251_right := by decide +kernel

private def box36653_9_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram251_left.bind (run row36653Orientation.signs 8 0x8160813061203120618481626052326165316431432165206120428661846032326164315380438061846483405154804380318082508150))).map Grid.toRows)
private def box36653_9_gram252_run0 : Option (Grid 11) := box36653_9_gram252_run0Rows.map Grid.ofRows
private theorem box36653_9_gram252_run0_eq : (box36653_9_gram251_left.bind (run row36653Orientation.signs 8 0x8160813061203120618481626052326165316431432165206120428661846032326164315380438061846483405154804380318082508150)) = box36653_9_gram252_run0 := by decide +kernel

private def box36653_9_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram252_run0.bind (run row36653Orientation.signs 8 0x81608130612031206184816260523261653164314321652061204286618460323261643153804380))).map Grid.toRows)
private def box36653_9_gram252_run8 : Option (Grid 11) := box36653_9_gram252_run8Rows.map Grid.ofRows
private theorem box36653_9_gram252_run8_eq : (box36653_9_gram252_run0.bind (run row36653Orientation.signs 8 0x81608130612031206184816260523261653164314321652061204286618460323261643153804380)) = box36653_9_gram252_run8 := by decide +kernel

private def box36653_9_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram252_run8.bind (run row36653Orientation.signs 8 0x816081306120312061848162605232616531643143216520))).map Grid.toRows)
private def box36653_9_gram252_run16 : Option (Grid 11) := box36653_9_gram252_run16Rows.map Grid.ofRows
private theorem box36653_9_gram252_run16_eq : (box36653_9_gram252_run8.bind (run row36653Orientation.signs 8 0x816081306120312061848162605232616531643143216520)) = box36653_9_gram252_run16 := by decide +kernel

private def box36653_9_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram252_run16.bind (run row36653Orientation.signs 4 0x8160813061203120))).map Grid.toRows)
private def box36653_9_gram252_run24 : Option (Grid 11) := box36653_9_gram252_run24Rows.map Grid.ofRows
private theorem box36653_9_gram252_run24_eq : (box36653_9_gram252_run16.bind (run row36653Orientation.signs 4 0x8160813061203120)) = box36653_9_gram252_run24 := by decide +kernel

private theorem box36653_9_gram252_run : box36653_9_gram251_left.bind (run row36653Orientation.signs 28 0x8160813061203120618481626052326165316431432165206120428661846032326164315380438061846483405154804380318082508150) = box36653_9_gram252_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x8160813061203120618481626052326165316431432165206120428661846032326164315380438061846483405154804380318082508150 box36653_9_gram252_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x81608130612031206184816260523261653164314321652061204286618460323261643153804380 box36653_9_gram252_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x816081306120312061848162605232616531643143216520 box36653_9_gram252_run16_eq (box36653_9_gram252_run24_eq)))

def box36653_9_gram252 : Tree 11 := .close 28 0x8160813061203120618481626052326165316431432165206120428661846032326164315380438061846483405154804380318082508150
private theorem box36653_9_gram252_checked : box36653_9_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram251_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram252_run (by decide +kernel)

private def box36653_9_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram251_right.bind (run row36653Orientation.signs 8 0x54205410421042864086406360524051653164315431612053a86184a354648360525431658053804380318082508150))).map Grid.toRows)
private def box36653_9_gram253_run0 : Option (Grid 11) := box36653_9_gram253_run0Rows.map Grid.ofRows
private theorem box36653_9_gram253_run0_eq : (box36653_9_gram251_right.bind (run row36653Orientation.signs 8 0x54205410421042864086406360524051653164315431612053a86184a354648360525431658053804380318082508150)) = box36653_9_gram253_run0 := by decide +kernel

private def box36653_9_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram253_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086406360524051653164315431612053a86184a3546483))).map Grid.toRows)
private def box36653_9_gram253_run8 : Option (Grid 11) := box36653_9_gram253_run8Rows.map Grid.ofRows
private theorem box36653_9_gram253_run8_eq : (box36653_9_gram253_run0.bind (run row36653Orientation.signs 8 0x54205410421042864086406360524051653164315431612053a86184a3546483)) = box36653_9_gram253_run8 := by decide +kernel

private def box36653_9_gram253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram253_run8.bind (run row36653Orientation.signs 8 0x54205410421042864086406360524051))).map Grid.toRows)
private def box36653_9_gram253_run16 : Option (Grid 11) := box36653_9_gram253_run16Rows.map Grid.ofRows
private theorem box36653_9_gram253_run16_eq : (box36653_9_gram253_run8.bind (run row36653Orientation.signs 8 0x54205410421042864086406360524051)) = box36653_9_gram253_run16 := by decide +kernel

private theorem box36653_9_gram253_run : box36653_9_gram251_right.bind (run row36653Orientation.signs 24 0x54205410421042864086406360524051653164315431612053a86184a354648360525431658053804380318082508150) = box36653_9_gram253_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x54205410421042864086406360524051653164315431612053a86184a354648360525431658053804380318082508150 box36653_9_gram253_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x54205410421042864086406360524051653164315431612053a86184a3546483 box36653_9_gram253_run8_eq (box36653_9_gram253_run16_eq))

def box36653_9_gram253 : Tree 11 := .close 24 0x54205410421042864086406360524051653164315431612053a86184a354648360525431658053804380318082508150
private theorem box36653_9_gram253_checked : box36653_9_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram251_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram253_run (by decide +kernel)

def box36653_9_gram251 : Tree 11 := .split 15 0xa38443805320612031206032405154803210425140515480318081502150 0 8 (85348871611685) box36653_9_gram252 box36653_9_gram253
private theorem box36653_9_gram251_checked : box36653_9_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram250_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram251_run box36653_9_gram251_left_eq box36653_9_gram251_right_eq box36653_9_gram252_checked box36653_9_gram253_checked

private def box36653_9_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram250_right.bind (run row36653Orientation.signs 8 0x61846453605240515480438032606520532060524051548065203120321040856052405165805480318081502150))).map Grid.toRows)
private def box36653_9_gram254_run0 : Option (Grid 11) := box36653_9_gram254_run0Rows.map Grid.ofRows
private theorem box36653_9_gram254_run0_eq : (box36653_9_gram250_right.bind (run row36653Orientation.signs 8 0x61846453605240515480438032606520532060524051548065203120321040856052405165805480318081502150)) = box36653_9_gram254_run0 := by decide +kernel

private def box36653_9_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram254_run0.bind (run row36653Orientation.signs 8 0x618464536052405154804380326065205320605240515480652031203210))).map Grid.toRows)
private def box36653_9_gram254_run8 : Option (Grid 11) := box36653_9_gram254_run8Rows.map Grid.ofRows
private theorem box36653_9_gram254_run8_eq : (box36653_9_gram254_run0.bind (run row36653Orientation.signs 8 0x618464536052405154804380326065205320605240515480652031203210)) = box36653_9_gram254_run8 := by decide +kernel

private def box36653_9_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram254_run8.bind (run row36653Orientation.signs 7 0x6184645360524051548043803260))).map Grid.toRows)
private def box36653_9_gram254_run16 : Option (Grid 11) := box36653_9_gram254_run16Rows.map Grid.ofRows
private theorem box36653_9_gram254_run16_eq : (box36653_9_gram254_run8.bind (run row36653Orientation.signs 7 0x6184645360524051548043803260)) = box36653_9_gram254_run16 := by decide +kernel

private theorem box36653_9_gram254_run : box36653_9_gram250_right.bind (run row36653Orientation.signs 23 0x61846453605240515480438032606520532060524051548065203120321040856052405165805480318081502150) = box36653_9_gram254_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x61846453605240515480438032606520532060524051548065203120321040856052405165805480318081502150 box36653_9_gram254_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x618464536052405154804380326065205320605240515480652031203210 box36653_9_gram254_run8_eq (box36653_9_gram254_run16_eq))

private def box36653_9_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram254_run16 0 0 0 8 (85348871611685) false).map Grid.toRows)
private def box36653_9_gram254_left : Option (Grid 11) := box36653_9_gram254_leftRows.map Grid.ofRows
private theorem box36653_9_gram254_left_eq : splitChild? row36653Orientation.signs box36653_9_gram254_run16 0 0 0 8 (85348871611685) false = box36653_9_gram254_left := by decide +kernel

private def box36653_9_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram254_run16 0 0 0 8 (85348871611685) true).map Grid.toRows)
private def box36653_9_gram254_right : Option (Grid 11) := box36653_9_gram254_rightRows.map Grid.ofRows
private theorem box36653_9_gram254_right_eq : splitChild? row36653Orientation.signs box36653_9_gram254_run16 0 0 0 8 (85348871611685) true = box36653_9_gram254_right := by decide +kernel

private def box36653_9_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram254_left.bind (run row36653Orientation.signs 8 0x5042425140515410428640866084406360524051653164315431432143806520321053a842866184a3546052613240516431658054805380438031808250815061204210))).map Grid.toRows)
private def box36653_9_gram255_run0 : Option (Grid 11) := box36653_9_gram255_run0Rows.map Grid.ofRows
private theorem box36653_9_gram255_run0_eq : (box36653_9_gram254_left.bind (run row36653Orientation.signs 8 0x5042425140515410428640866084406360524051653164315431432143806520321053a842866184a3546052613240516431658054805380438031808250815061204210)) = box36653_9_gram255_run0 := by decide +kernel

private def box36653_9_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram255_run0.bind (run row36653Orientation.signs 8 0x5042425140515410428640866084406360524051653164315431432143806520321053a842866184a35460526132405164316580))).map Grid.toRows)
private def box36653_9_gram255_run8 : Option (Grid 11) := box36653_9_gram255_run8Rows.map Grid.ofRows
private theorem box36653_9_gram255_run8_eq : (box36653_9_gram255_run0.bind (run row36653Orientation.signs 8 0x5042425140515410428640866084406360524051653164315431432143806520321053a842866184a35460526132405164316580)) = box36653_9_gram255_run8 := by decide +kernel

private def box36653_9_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram255_run8.bind (run row36653Orientation.signs 8 0x5042425140515410428640866084406360524051653164315431432143806520321053a8))).map Grid.toRows)
private def box36653_9_gram255_run16 : Option (Grid 11) := box36653_9_gram255_run16Rows.map Grid.ofRows
private theorem box36653_9_gram255_run16_eq : (box36653_9_gram255_run8.bind (run row36653Orientation.signs 8 0x5042425140515410428640866084406360524051653164315431432143806520321053a8)) = box36653_9_gram255_run16 := by decide +kernel

private def box36653_9_gram255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram255_run16.bind (run row36653Orientation.signs 8 0x5042425140515410428640866084406360524051))).map Grid.toRows)
private def box36653_9_gram255_run24 : Option (Grid 11) := box36653_9_gram255_run24Rows.map Grid.ofRows
private theorem box36653_9_gram255_run24_eq : (box36653_9_gram255_run16.bind (run row36653Orientation.signs 8 0x5042425140515410428640866084406360524051)) = box36653_9_gram255_run24 := by decide +kernel

private def box36653_9_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram255_run24.bind (run row36653Orientation.signs 2 0x50424251))).map Grid.toRows)
private def box36653_9_gram255_run32 : Option (Grid 11) := box36653_9_gram255_run32Rows.map Grid.ofRows
private theorem box36653_9_gram255_run32_eq : (box36653_9_gram255_run24.bind (run row36653Orientation.signs 2 0x50424251)) = box36653_9_gram255_run32 := by decide +kernel

private theorem box36653_9_gram255_run : box36653_9_gram254_left.bind (run row36653Orientation.signs 34 0x5042425140515410428640866084406360524051653164315431432143806520321053a842866184a3546052613240516431658054805380438031808250815061204210) = box36653_9_gram255_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x5042425140515410428640866084406360524051653164315431432143806520321053a842866184a3546052613240516431658054805380438031808250815061204210 box36653_9_gram255_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x5042425140515410428640866084406360524051653164315431432143806520321053a842866184a35460526132405164316580 box36653_9_gram255_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x5042425140515410428640866084406360524051653164315431432143806520321053a8 box36653_9_gram255_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x5042425140515410428640866084406360524051 box36653_9_gram255_run24_eq (box36653_9_gram255_run32_eq))))

def box36653_9_gram255 : Tree 11 := .close 34 0x5042425140515410428640866084406360524051653164315431432143806520321053a842866184a3546052613240516431658054805380438031808250815061204210
private theorem box36653_9_gram255_checked : box36653_9_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram254_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram255_run (by decide +kernel)

private def box36653_9_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram254_right.bind (run row36653Orientation.signs 8 0x4086605264316520612065a8a643605265804380))).map Grid.toRows)
private def box36653_9_gram256_run0 : Option (Grid 11) := box36653_9_gram256_run0Rows.map Grid.ofRows
private theorem box36653_9_gram256_run0_eq : (box36653_9_gram254_right.bind (run row36653Orientation.signs 8 0x4086605264316520612065a8a643605265804380)) = box36653_9_gram256_run0 := by decide +kernel

private def box36653_9_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram256_run0.bind (run row36653Orientation.signs 2 0x40866052))).map Grid.toRows)
private def box36653_9_gram256_run8 : Option (Grid 11) := box36653_9_gram256_run8Rows.map Grid.ofRows
private theorem box36653_9_gram256_run8_eq : (box36653_9_gram256_run0.bind (run row36653Orientation.signs 2 0x40866052)) = box36653_9_gram256_run8 := by decide +kernel

private theorem box36653_9_gram256_run : box36653_9_gram254_right.bind (run row36653Orientation.signs 10 0x4086605264316520612065a8a643605265804380) = box36653_9_gram256_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4086605264316520612065a8a643605265804380 box36653_9_gram256_run0_eq (box36653_9_gram256_run8_eq)

def box36653_9_gram256 : Tree 11 := .close 10 0x4086605264316520612065a8a643605265804380
private theorem box36653_9_gram256_checked : box36653_9_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram254_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram256_run (by decide +kernel)

def box36653_9_gram254 : Tree 11 := .split 23 0x61846453605240515480438032606520532060524051548065203120321040856052405165805480318081502150 0 8 (85348871611685) box36653_9_gram255 box36653_9_gram256
private theorem box36653_9_gram254_checked : box36653_9_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram250_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram254_run box36653_9_gram254_left_eq box36653_9_gram254_right_eq box36653_9_gram255_checked box36653_9_gram256_checked

def box36653_9_gram250 : Tree 11 := .split 0 0x0 0 5 (185942216481569) box36653_9_gram251 box36653_9_gram254
private theorem box36653_9_gram250_checked : box36653_9_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram248_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram250_run box36653_9_gram250_left_eq box36653_9_gram250_right_eq box36653_9_gram251_checked box36653_9_gram254_checked

def box36653_9_gram248 : Tree 11 := .split 0 0x0 5 8 (-123071375937893) box36653_9_gram249 box36653_9_gram250
private theorem box36653_9_gram248_checked : box36653_9_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram232_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram248_run box36653_9_gram248_left_eq box36653_9_gram248_right_eq box36653_9_gram249_checked box36653_9_gram250_checked

def box36653_9_gram232 : Tree 11 := .split 0 0x0 0 8 (72774703502950) box36653_9_gram233 box36653_9_gram248
theorem box36653_9_gram232_checked : box36653_9_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram212_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram232_run box36653_9_gram232_left_eq box36653_9_gram232_right_eq box36653_9_gram233_checked box36653_9_gram248_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

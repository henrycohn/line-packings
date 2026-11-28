module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2527_left.bind (run row27686Orientation.signs 1 0x7653))).map Grid.toRows)
private def box27686_30_gram2528_run0 : Option (Grid 12) := box27686_30_gram2528_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2528_run0_eq : (box27686_30_gram2527_left.bind (run row27686Orientation.signs 1 0x7653)) = box27686_30_gram2528_run0 := by decide +kernel

private theorem box27686_30_gram2528_run : box27686_30_gram2527_left.bind (run row27686Orientation.signs 1 0x7653) = box27686_30_gram2528_run0 :=
  box27686_30_gram2528_run0_eq

private def box27686_30_gram2528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2528_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram2528_left : Option (Grid 12) := box27686_30_gram2528_leftRows.map Grid.ofRows
private theorem box27686_30_gram2528_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2528_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram2528_left := by decide +kernel

private def box27686_30_gram2528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2528_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram2528_right : Option (Grid 12) := box27686_30_gram2528_rightRows.map Grid.ofRows
private theorem box27686_30_gram2528_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2528_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram2528_right := by decide +kernel

private def box27686_30_gram2529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2528_left.bind (run row27686Orientation.signs 8 0xa653635243a7527375a1a471a3715371))).map Grid.toRows)
private def box27686_30_gram2529_run0 : Option (Grid 12) := box27686_30_gram2529_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2529_run0_eq : (box27686_30_gram2528_left.bind (run row27686Orientation.signs 8 0xa653635243a7527375a1a471a3715371)) = box27686_30_gram2529_run0 := by decide +kernel

private theorem box27686_30_gram2529_run : box27686_30_gram2528_left.bind (run row27686Orientation.signs 8 0xa653635243a7527375a1a471a3715371) = box27686_30_gram2529_run0 :=
  box27686_30_gram2529_run0_eq

private def box27686_30_gram2529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2529_run0 0 0 3 7 (39405954205447) false).map Grid.toRows)
private def box27686_30_gram2529_left : Option (Grid 12) := box27686_30_gram2529_leftRows.map Grid.ofRows
private theorem box27686_30_gram2529_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2529_run0 0 0 3 7 (39405954205447) false = box27686_30_gram2529_left := by decide +kernel

private def box27686_30_gram2529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2529_run0 0 0 3 7 (39405954205447) true).map Grid.toRows)
private def box27686_30_gram2529_right : Option (Grid 12) := box27686_30_gram2529_rightRows.map Grid.ofRows
private theorem box27686_30_gram2529_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2529_run0 0 0 3 7 (39405954205447) true = box27686_30_gram2529_right := by decide +kernel

private def box27686_30_gram2530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2529_left.bind (run row27686Orientation.signs 32 0x61a5a273217332102173a621321061a5a273217332102173321021733210217332108173217387a132108173217387a132108173217387a132108273817321739731a94032109143904340312130321043a7a97487a32173a073a37143717031))).map Grid.toRows)
private def box27686_30_gram2530_run0 : Option (Grid 12) := box27686_30_gram2530_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2530_run0_eq : (box27686_30_gram2529_left.bind (run row27686Orientation.signs 32 0x61a5a273217332102173a621321061a5a273217332102173321021733210217332108173217387a132108173217387a132108173217387a132108273817321739731a94032109143904340312130321043a7a97487a32173a073a37143717031)) = box27686_30_gram2530_run0 := by decide +kernel

private def box27686_30_gram2530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2530_run0.bind (run row27686Orientation.signs 16 0x61a5a273217332102173a621321061a5a2732173321021733210217332102173))).map Grid.toRows)
private def box27686_30_gram2530_run32 : Option (Grid 12) := box27686_30_gram2530_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2530_run32_eq : (box27686_30_gram2530_run0.bind (run row27686Orientation.signs 16 0x61a5a273217332102173a621321061a5a2732173321021733210217332102173)) = box27686_30_gram2530_run32 := by decide +kernel

private theorem box27686_30_gram2530_run : box27686_30_gram2529_left.bind (run row27686Orientation.signs 48 0x61a5a273217332102173a621321061a5a273217332102173321021733210217332108173217387a132108173217387a132108173217387a132108273817321739731a94032109143904340312130321043a7a97487a32173a073a37143717031) = box27686_30_gram2530_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x61a5a273217332102173a621321061a5a273217332102173321021733210217332108173217387a132108173217387a132108173217387a132108273817321739731a94032109143904340312130321043a7a97487a32173a073a37143717031 box27686_30_gram2530_run0_eq (box27686_30_gram2530_run32_eq)

private def box27686_30_gram2530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2530_run32 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2530_left : Option (Grid 12) := box27686_30_gram2530_leftRows.map Grid.ofRows
private theorem box27686_30_gram2530_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2530_run32 0 0 1 10 (125308936066736) false = box27686_30_gram2530_left := by decide +kernel

private def box27686_30_gram2530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2530_run32 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2530_right : Option (Grid 12) := box27686_30_gram2530_rightRows.map Grid.ofRows
private theorem box27686_30_gram2530_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2530_run32 0 0 1 10 (125308936066736) true = box27686_30_gram2530_right := by decide +kernel

private def box27686_30_gram2531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2530_left.bind (run row27686Orientation.signs 23 0x8162826186b996b898b682738173967186217621984084a761a587a382a380a3a273a073807382a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2531_run0 : Option (Grid 12) := box27686_30_gram2531_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2531_run0_eq : (box27686_30_gram2530_left.bind (run row27686Orientation.signs 23 0x8162826186b996b898b682738173967186217621984084a761a587a382a380a3a273a073807382a1a471a371a621)) = box27686_30_gram2531_run0 := by decide +kernel

private theorem box27686_30_gram2531_run : box27686_30_gram2530_left.bind (run row27686Orientation.signs 23 0x8162826186b996b898b682738173967186217621984084a761a587a382a380a3a273a073807382a1a471a371a621) = box27686_30_gram2531_run0 :=
  box27686_30_gram2531_run0_eq

def box27686_30_gram2531 : Tree 12 := .close 23 0x8162826186b996b898b682738173967186217621984084a761a587a382a380a3a273a073807382a1a471a371a621
private theorem box27686_30_gram2531_checked : box27686_30_gram2531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2530_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2531_run (by decide +kernel)

private def box27686_30_gram2532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2530_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a36072605264a19671973150318621a9409840914086b996b884a798b661a582a390a35273817380735073914387a19671537197314031a62186217621a94098409140321084a743a761a587a382a390a3a27381732173a073807387a175a182a1a471a371a6213210))).map Grid.toRows)
private def box27686_30_gram2532_run0 : Option (Grid 12) := box27686_30_gram2532_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2532_run0_eq : (box27686_30_gram2530_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b690a36072605264a19671973150318621a9409840914086b996b884a798b661a582a390a35273817380735073914387a19671537197314031a62186217621a94098409140321084a743a761a587a382a390a3a27381732173a073807387a175a182a1a471a371a6213210)) = box27686_30_gram2532_run0 := by decide +kernel

private def box27686_30_gram2532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2532_run0.bind (run row27686Orientation.signs 27 0x6431649063b996b8b39898b690a36072605264a19671973150318621a9409840914086b996b884a798b661a582a390a3527381738073))).map Grid.toRows)
private def box27686_30_gram2532_run32 : Option (Grid 12) := box27686_30_gram2532_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2532_run32_eq : (box27686_30_gram2532_run0.bind (run row27686Orientation.signs 27 0x6431649063b996b8b39898b690a36072605264a19671973150318621a9409840914086b996b884a798b661a582a390a3527381738073)) = box27686_30_gram2532_run32 := by decide +kernel

private theorem box27686_30_gram2532_run : box27686_30_gram2530_right.bind (run row27686Orientation.signs 59 0x6431649063b996b8b39898b690a36072605264a19671973150318621a9409840914086b996b884a798b661a582a390a35273817380735073914387a19671537197314031a62186217621a94098409140321084a743a761a587a382a390a3a27381732173a073807387a175a182a1a471a371a6213210) = box27686_30_gram2532_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x6431649063b996b8b39898b690a36072605264a19671973150318621a9409840914086b996b884a798b661a582a390a35273817380735073914387a19671537197314031a62186217621a94098409140321084a743a761a587a382a390a3a27381732173a073807387a175a182a1a471a371a6213210 box27686_30_gram2532_run0_eq (box27686_30_gram2532_run32_eq)

def box27686_30_gram2532 : Tree 12 := .close 59 0x6431649063b996b8b39898b690a36072605264a19671973150318621a9409840914086b996b884a798b661a582a390a35273817380735073914387a19671537197314031a62186217621a94098409140321084a743a761a587a382a390a3a27381732173a073807387a175a182a1a471a371a6213210
private theorem box27686_30_gram2532_checked : box27686_30_gram2532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2530_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2532_run (by decide +kernel)

def box27686_30_gram2530 : Tree 12 := .split 48 0x61a5a273217332102173a621321061a5a273217332102173321021733210217332108173217387a132108173217387a132108173217387a132108273817321739731a94032109143904340312130321043a7a97487a32173a073a37143717031 1 10 (125308936066736) box27686_30_gram2531 box27686_30_gram2532
private theorem box27686_30_gram2530_checked : box27686_30_gram2530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2529_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2530_run box27686_30_gram2530_left_eq box27686_30_gram2530_right_eq box27686_30_gram2531_checked box27686_30_gram2532_checked

private def box27686_30_gram2533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2529_right.bind (run row27686Orientation.signs 26 0x61a582738173217387a1a621321061a52173a621321061a521739143904397314031321043a787a3a27321739143a37143717031))).map Grid.toRows)
private def box27686_30_gram2533_run0 : Option (Grid 12) := box27686_30_gram2533_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2533_run0_eq : (box27686_30_gram2529_right.bind (run row27686Orientation.signs 26 0x61a582738173217387a1a621321061a52173a621321061a521739143904397314031321043a787a3a27321739143a37143717031)) = box27686_30_gram2533_run0 := by decide +kernel

private theorem box27686_30_gram2533_run : box27686_30_gram2529_right.bind (run row27686Orientation.signs 26 0x61a582738173217387a1a621321061a52173a621321061a521739143904397314031321043a787a3a27321739143a37143717031) = box27686_30_gram2533_run0 :=
  box27686_30_gram2533_run0_eq

private def box27686_30_gram2533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2533_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2533_left : Option (Grid 12) := box27686_30_gram2533_leftRows.map Grid.ofRows
private theorem box27686_30_gram2533_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2533_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2533_left := by decide +kernel

private def box27686_30_gram2533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2533_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2533_right : Option (Grid 12) := box27686_30_gram2533_rightRows.map Grid.ofRows
private theorem box27686_30_gram2533_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2533_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2533_right := by decide +kernel

private def box27686_30_gram2534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2533_left.bind (run row27686Orientation.signs 27 0x8162826186b996b898b661a5827381739671a6218621984084a7617587a382a380a3a27382738173a073807387a175a1a471a3717621))).map Grid.toRows)
private def box27686_30_gram2534_run0 : Option (Grid 12) := box27686_30_gram2534_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2534_run0_eq : (box27686_30_gram2533_left.bind (run row27686Orientation.signs 27 0x8162826186b996b898b661a5827381739671a6218621984084a7617587a382a380a3a27382738173a073807387a175a1a471a3717621)) = box27686_30_gram2534_run0 := by decide +kernel

private theorem box27686_30_gram2534_run : box27686_30_gram2533_left.bind (run row27686Orientation.signs 27 0x8162826186b996b898b661a5827381739671a6218621984084a7617587a382a380a3a27382738173a073807387a175a1a471a3717621) = box27686_30_gram2534_run0 :=
  box27686_30_gram2534_run0_eq

def box27686_30_gram2534 : Tree 12 := .close 27 0x8162826186b996b898b661a5827381739671a6218621984084a7617587a382a380a3a27382738173a073807387a175a1a471a3717621
private theorem box27686_30_gram2534_checked : box27686_30_gram2534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2533_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2534_run (by decide +kernel)

private def box27686_30_gram2535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2533_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671973186219840914086b996b884a798b661a58273527381738073914387a1967153714031a621862176219840321084a743a7617587a382a3a27381732173807387a175a182a1a471a37176213210))).map Grid.toRows)
private def box27686_30_gram2535_run0 : Option (Grid 12) := box27686_30_gram2535_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2535_run0_eq : (box27686_30_gram2533_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671973186219840914086b996b884a798b661a58273527381738073914387a1967153714031a621862176219840321084a743a7617587a382a3a27381732173807387a175a182a1a471a37176213210)) = box27686_30_gram2535_run0 := by decide +kernel

private def box27686_30_gram2535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2535_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b663529671973186219840914086b996b884a7))).map Grid.toRows)
private def box27686_30_gram2535_run32 : Option (Grid 12) := box27686_30_gram2535_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2535_run32_eq : (box27686_30_gram2535_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b663529671973186219840914086b996b884a7)) = box27686_30_gram2535_run32 := by decide +kernel

private theorem box27686_30_gram2535_run : box27686_30_gram2533_right.bind (run row27686Orientation.signs 45 0x63b996b8b39898b663529671973186219840914086b996b884a798b661a58273527381738073914387a1967153714031a621862176219840321084a743a7617587a382a3a27381732173807387a175a182a1a471a37176213210) = box27686_30_gram2535_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b663529671973186219840914086b996b884a798b661a58273527381738073914387a1967153714031a621862176219840321084a743a7617587a382a3a27381732173807387a175a182a1a471a37176213210 box27686_30_gram2535_run0_eq (box27686_30_gram2535_run32_eq)

def box27686_30_gram2535 : Tree 12 := .close 45 0x63b996b8b39898b663529671973186219840914086b996b884a798b661a58273527381738073914387a1967153714031a621862176219840321084a743a7617587a382a3a27381732173807387a175a182a1a471a37176213210
private theorem box27686_30_gram2535_checked : box27686_30_gram2535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2533_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2535_run (by decide +kernel)

def box27686_30_gram2533 : Tree 12 := .split 26 0x61a582738173217387a1a621321061a52173a621321061a521739143904397314031321043a787a3a27321739143a37143717031 1 10 (125308936066736) box27686_30_gram2534 box27686_30_gram2535
private theorem box27686_30_gram2533_checked : box27686_30_gram2533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2529_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2533_run box27686_30_gram2533_left_eq box27686_30_gram2533_right_eq box27686_30_gram2534_checked box27686_30_gram2535_checked

def box27686_30_gram2529 : Tree 12 := .split 8 0xa653635243a7527375a1a471a3715371 3 7 (39405954205447) box27686_30_gram2530 box27686_30_gram2533
private theorem box27686_30_gram2529_checked : box27686_30_gram2529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2528_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2529_run box27686_30_gram2529_left_eq box27686_30_gram2529_right_eq box27686_30_gram2530_checked box27686_30_gram2533_checked

private def box27686_30_gram2536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2528_right.bind (run row27686Orientation.signs 3 0xa47153714371))).map Grid.toRows)
private def box27686_30_gram2536_run0 : Option (Grid 12) := box27686_30_gram2536_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2536_run0_eq : (box27686_30_gram2528_right.bind (run row27686Orientation.signs 3 0xa47153714371)) = box27686_30_gram2536_run0 := by decide +kernel

private theorem box27686_30_gram2536_run : box27686_30_gram2528_right.bind (run row27686Orientation.signs 3 0xa47153714371) = box27686_30_gram2536_run0 :=
  box27686_30_gram2536_run0_eq

private def box27686_30_gram2536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2536_run0 0 0 3 7 (39405954205447) false).map Grid.toRows)
private def box27686_30_gram2536_left : Option (Grid 12) := box27686_30_gram2536_leftRows.map Grid.ofRows
private theorem box27686_30_gram2536_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2536_run0 0 0 3 7 (39405954205447) false = box27686_30_gram2536_left := by decide +kernel

private def box27686_30_gram2536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2536_run0 0 0 3 7 (39405954205447) true).map Grid.toRows)
private def box27686_30_gram2536_right : Option (Grid 12) := box27686_30_gram2536_rightRows.map Grid.ofRows
private theorem box27686_30_gram2536_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2536_run0 0 0 3 7 (39405954205447) true = box27686_30_gram2536_right := by decide +kernel

private def box27686_30_gram2537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2536_left.bind (run row27686Orientation.signs 32 0x321061a5a2732173a6212130321061a5a273827321737032a6212130321061a5b79497314231a62191402130321061a5a273217340312130321043a787a32173a3717031))).map Grid.toRows)
private def box27686_30_gram2537_run0 : Option (Grid 12) := box27686_30_gram2537_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2537_run0_eq : (box27686_30_gram2536_left.bind (run row27686Orientation.signs 32 0x321061a5a2732173a6212130321061a5a273827321737032a6212130321061a5b79497314231a62191402130321061a5a273217340312130321043a787a32173a3717031)) = box27686_30_gram2537_run0 := by decide +kernel

private def box27686_30_gram2537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2537_run0.bind (run row27686Orientation.signs 2 0x321061a5))).map Grid.toRows)
private def box27686_30_gram2537_run32 : Option (Grid 12) := box27686_30_gram2537_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2537_run32_eq : (box27686_30_gram2537_run0.bind (run row27686Orientation.signs 2 0x321061a5)) = box27686_30_gram2537_run32 := by decide +kernel

private theorem box27686_30_gram2537_run : box27686_30_gram2536_left.bind (run row27686Orientation.signs 34 0x321061a5a2732173a6212130321061a5a273827321737032a6212130321061a5b79497314231a62191402130321061a5a273217340312130321043a787a32173a3717031) = box27686_30_gram2537_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x321061a5a2732173a6212130321061a5a273827321737032a6212130321061a5b79497314231a62191402130321061a5a273217340312130321043a787a32173a3717031 box27686_30_gram2537_run0_eq (box27686_30_gram2537_run32_eq)

private def box27686_30_gram2537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2537_run32 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2537_left : Option (Grid 12) := box27686_30_gram2537_leftRows.map Grid.ofRows
private theorem box27686_30_gram2537_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2537_run32 0 0 1 10 (125308936066736) false = box27686_30_gram2537_left := by decide +kernel

private def box27686_30_gram2537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2537_run32 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2537_right : Option (Grid 12) := box27686_30_gram2537_rightRows.map Grid.ofRows
private theorem box27686_30_gram2537_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2537_run32 0 0 1 10 (125308936066736) true = box27686_30_gram2537_right := by decide +kernel

private def box27686_30_gram2538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2537_left.bind (run row27686Orientation.signs 32 0x7632763163b996b898b6b37661a5b785b375b78363718541a621862176219840964096b898b6b58664a561a58573817380736072605287a185a184a1847164715031a621862176219840964064a561a5527381738073507384a287a164715371a6217621602184a761a587a382a3a273817387a175a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2538_run0 : Option (Grid 12) := box27686_30_gram2538_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2538_run0_eq : (box27686_30_gram2537_left.bind (run row27686Orientation.signs 32 0x7632763163b996b898b6b37661a5b785b375b78363718541a621862176219840964096b898b6b58664a561a58573817380736072605287a185a184a1847164715031a621862176219840964064a561a5527381738073507384a287a164715371a6217621602184a761a587a382a3a273817387a175a154a182a1a471a371a621)) = box27686_30_gram2538_run0 := by decide +kernel

private def box27686_30_gram2538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2538_run0.bind (run row27686Orientation.signs 32 0x7632763163b996b898b6b37661a5b785b375b78363718541a621862176219840964096b898b6b58664a561a58573817380736072605287a185a184a184716471))).map Grid.toRows)
private def box27686_30_gram2538_run32 : Option (Grid 12) := box27686_30_gram2538_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2538_run32_eq : (box27686_30_gram2538_run0.bind (run row27686Orientation.signs 32 0x7632763163b996b898b6b37661a5b785b375b78363718541a621862176219840964096b898b6b58664a561a58573817380736072605287a185a184a184716471)) = box27686_30_gram2538_run32 := by decide +kernel

private theorem box27686_30_gram2538_run : box27686_30_gram2537_left.bind (run row27686Orientation.signs 64 0x7632763163b996b898b6b37661a5b785b375b78363718541a621862176219840964096b898b6b58664a561a58573817380736072605287a185a184a1847164715031a621862176219840964064a561a5527381738073507384a287a164715371a6217621602184a761a587a382a3a273817387a175a154a182a1a471a371a621) = box27686_30_gram2538_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x7632763163b996b898b6b37661a5b785b375b78363718541a621862176219840964096b898b6b58664a561a58573817380736072605287a185a184a1847164715031a621862176219840964064a561a5527381738073507384a287a164715371a6217621602184a761a587a382a3a273817387a175a154a182a1a471a371a621 box27686_30_gram2538_run0_eq (box27686_30_gram2538_run32_eq)

def box27686_30_gram2538 : Tree 12 := .close 64 0x7632763163b996b898b6b37661a5b785b375b78363718541a621862176219840964096b898b6b58664a561a58573817380736072605287a185a184a1847164715031a621862176219840964064a561a5527381738073507384a287a164715371a6217621602184a761a587a382a3a273817387a175a154a182a1a471a371a621
private theorem box27686_30_gram2538_checked : box27686_30_gram2538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2537_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2538_run (by decide +kernel)

private def box27686_30_gram2539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2537_right.bind (run row27686Orientation.signs 5 0x43a761a554a182a1a371))).map Grid.toRows)
private def box27686_30_gram2539_run0 : Option (Grid 12) := box27686_30_gram2539_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2539_run0_eq : (box27686_30_gram2537_right.bind (run row27686Orientation.signs 5 0x43a761a554a182a1a371)) = box27686_30_gram2539_run0 := by decide +kernel

private theorem box27686_30_gram2539_run : box27686_30_gram2537_right.bind (run row27686Orientation.signs 5 0x43a761a554a182a1a371) = box27686_30_gram2539_run0 :=
  box27686_30_gram2539_run0_eq

private def box27686_30_gram2539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2539_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2539_left : Option (Grid 12) := box27686_30_gram2539_leftRows.map Grid.ofRows
private theorem box27686_30_gram2539_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2539_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram2539_left := by decide +kernel

private def box27686_30_gram2539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2539_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2539_right : Option (Grid 12) := box27686_30_gram2539_rightRows.map Grid.ofRows
private theorem box27686_30_gram2539_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2539_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram2539_right := by decide +kernel

private def box27686_30_gram2540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2539_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b696716371973186217621984084a781a761a5617587a382a380a3a2732173a0739143904375a1a471a37143717031a6217621))).map Grid.toRows)
private def box27686_30_gram2540_run0 : Option (Grid 12) := box27686_30_gram2540_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2540_run0_eq : (box27686_30_gram2539_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b696716371973186217621984084a781a761a5617587a382a380a3a2732173a0739143904375a1a471a37143717031a6217621)) = box27686_30_gram2540_run0 := by decide +kernel

private theorem box27686_30_gram2540_run : box27686_30_gram2539_left.bind (run row27686Orientation.signs 29 0x63b996b8b39898b696716371973186217621984084a781a761a5617587a382a380a3a2732173a0739143904375a1a471a37143717031a6217621) = box27686_30_gram2540_run0 :=
  box27686_30_gram2540_run0_eq

def box27686_30_gram2540 : Tree 12 := .close 29 0x63b996b8b39898b696716371973186217621984084a781a761a5617587a382a380a3a2732173a0739143904375a1a471a37143717031a6217621
private theorem box27686_30_gram2540_checked : box27686_30_gram2540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2539_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2540_run (by decide +kernel)

private def box27686_30_gram2541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2539_right.bind (run row27686Orientation.signs 28 0xb265b593b28382735273b571b3715371b1766175b794b384957487a3b193b78397439543914384a2b16287a175a1a4715471a37143717621))).map Grid.toRows)
private def box27686_30_gram2541_run0 : Option (Grid 12) := box27686_30_gram2541_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2541_run0_eq : (box27686_30_gram2539_right.bind (run row27686Orientation.signs 28 0xb265b593b28382735273b571b3715371b1766175b794b384957487a3b193b78397439543914384a2b16287a175a1a4715471a37143717621)) = box27686_30_gram2541_run0 := by decide +kernel

private theorem box27686_30_gram2541_run : box27686_30_gram2539_right.bind (run row27686Orientation.signs 28 0xb265b593b28382735273b571b3715371b1766175b794b384957487a3b193b78397439543914384a2b16287a175a1a4715471a37143717621) = box27686_30_gram2541_run0 :=
  box27686_30_gram2541_run0_eq

def box27686_30_gram2541 : Tree 12 := .close 28 0xb265b593b28382735273b571b3715371b1766175b794b384957487a3b193b78397439543914384a2b16287a175a1a4715471a37143717621
private theorem box27686_30_gram2541_checked : box27686_30_gram2541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2539_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2541_run (by decide +kernel)

def box27686_30_gram2539 : Tree 12 := .split 5 0x43a761a554a182a1a371 1 7 (-35352679045231) box27686_30_gram2540 box27686_30_gram2541
private theorem box27686_30_gram2539_checked : box27686_30_gram2539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2537_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2539_run box27686_30_gram2539_left_eq box27686_30_gram2539_right_eq box27686_30_gram2540_checked box27686_30_gram2541_checked

def box27686_30_gram2537 : Tree 12 := .split 34 0x321061a5a2732173a6212130321061a5a273827321737032a6212130321061a5b79497314231a62191402130321061a5a273217340312130321043a787a32173a3717031 1 10 (125308936066736) box27686_30_gram2538 box27686_30_gram2539
private theorem box27686_30_gram2537_checked : box27686_30_gram2537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2536_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2537_run box27686_30_gram2537_left_eq box27686_30_gram2537_right_eq box27686_30_gram2538_checked box27686_30_gram2539_checked

private def box27686_30_gram2542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2536_right.bind (run row27686Orientation.signs 32 0x61a58273a6217621321061a5a6212130321061a52173a62161a5a6212130321061a5a6212130321061a5a27321303210b7942173973121303210217391432130321043a787a32173a37143717031))).map Grid.toRows)
private def box27686_30_gram2542_run0 : Option (Grid 12) := box27686_30_gram2542_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2542_run0_eq : (box27686_30_gram2536_right.bind (run row27686Orientation.signs 32 0x61a58273a6217621321061a5a6212130321061a52173a62161a5a6212130321061a5a6212130321061a5a27321303210b7942173973121303210217391432130321043a787a32173a37143717031)) = box27686_30_gram2542_run0 := by decide +kernel

private def box27686_30_gram2542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2542_run0.bind (run row27686Orientation.signs 7 0x61a58273a6217621321061a5a621))).map Grid.toRows)
private def box27686_30_gram2542_run32 : Option (Grid 12) := box27686_30_gram2542_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2542_run32_eq : (box27686_30_gram2542_run0.bind (run row27686Orientation.signs 7 0x61a58273a6217621321061a5a621)) = box27686_30_gram2542_run32 := by decide +kernel

private theorem box27686_30_gram2542_run : box27686_30_gram2536_right.bind (run row27686Orientation.signs 39 0x61a58273a6217621321061a5a6212130321061a52173a62161a5a6212130321061a5a6212130321061a5a27321303210b7942173973121303210217391432130321043a787a32173a37143717031) = box27686_30_gram2542_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x61a58273a6217621321061a5a6212130321061a52173a62161a5a6212130321061a5a6212130321061a5a27321303210b7942173973121303210217391432130321043a787a32173a37143717031 box27686_30_gram2542_run0_eq (box27686_30_gram2542_run32_eq)

private def box27686_30_gram2542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2542_run32 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2542_left : Option (Grid 12) := box27686_30_gram2542_leftRows.map Grid.ofRows
private theorem box27686_30_gram2542_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2542_run32 0 0 1 10 (125308936066736) false = box27686_30_gram2542_left := by decide +kernel

private def box27686_30_gram2542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2542_run32 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2542_right : Option (Grid 12) := box27686_30_gram2542_rightRows.map Grid.ofRows
private theorem box27686_30_gram2542_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2542_run32 0 0 1 10 (125308936066736) true = box27686_30_gram2542_right := by decide +kernel

private def box27686_30_gram2543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2542_left.bind (run row27686Orientation.signs 32 0x763263417631649063b996b898b6b37663756175b783763286219840964086b963b996b898b661a5b7856475b3758173807387a184a1b7816471a621862176219840964096b898b6b58661a56475b175b783817380736352605287a185a184a164715031a621862176219840964084a7b58661a564755273817380736052853287a16471537185414031a621862184a743a764a5617587a382a3a27352738173507387a175a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2543_run0 : Option (Grid 12) := box27686_30_gram2543_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2543_run0_eq : (box27686_30_gram2542_left.bind (run row27686Orientation.signs 32 0x763263417631649063b996b898b6b37663756175b783763286219840964086b963b996b898b661a5b7856475b3758173807387a184a1b7816471a621862176219840964096b898b6b58661a56475b175b783817380736352605287a185a184a164715031a621862176219840964084a7b58661a564755273817380736052853287a16471537185414031a621862184a743a764a5617587a382a3a27352738173507387a175a154a182a1a471a371a621)) = box27686_30_gram2543_run0 := by decide +kernel

private def box27686_30_gram2543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2543_run0.bind (run row27686Orientation.signs 32 0x763263417631649063b996b898b6b37663756175b783763286219840964086b963b996b898b661a5b7856475b3758173807387a184a1b7816471a621862176219840964096b898b6b58661a56475b175b783817380736352605287a185a184a164715031a621862176219840964084a7))).map Grid.toRows)
private def box27686_30_gram2543_run32 : Option (Grid 12) := box27686_30_gram2543_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2543_run32_eq : (box27686_30_gram2543_run0.bind (run row27686Orientation.signs 32 0x763263417631649063b996b898b6b37663756175b783763286219840964086b963b996b898b661a5b7856475b3758173807387a184a1b7816471a621862176219840964096b898b6b58661a56475b175b783817380736352605287a185a184a164715031a621862176219840964084a7)) = box27686_30_gram2543_run32 := by decide +kernel

private def box27686_30_gram2543_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2543_run32.bind (run row27686Orientation.signs 24 0x763263417631649063b996b898b6b37663756175b783763286219840964086b963b996b898b661a5b7856475b3758173))).map Grid.toRows)
private def box27686_30_gram2543_run64 : Option (Grid 12) := box27686_30_gram2543_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2543_run64_eq : (box27686_30_gram2543_run32.bind (run row27686Orientation.signs 24 0x763263417631649063b996b898b6b37663756175b783763286219840964086b963b996b898b661a5b7856475b3758173)) = box27686_30_gram2543_run64 := by decide +kernel

private theorem box27686_30_gram2543_run : box27686_30_gram2542_left.bind (run row27686Orientation.signs 88 0x763263417631649063b996b898b6b37663756175b783763286219840964086b963b996b898b661a5b7856475b3758173807387a184a1b7816471a621862176219840964096b898b6b58661a56475b175b783817380736352605287a185a184a164715031a621862176219840964084a7b58661a564755273817380736052853287a16471537185414031a621862184a743a764a5617587a382a3a27352738173507387a175a154a182a1a471a371a621) = box27686_30_gram2543_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x763263417631649063b996b898b6b37663756175b783763286219840964086b963b996b898b661a5b7856475b3758173807387a184a1b7816471a621862176219840964096b898b6b58661a56475b175b783817380736352605287a185a184a164715031a621862176219840964084a7b58661a564755273817380736052853287a16471537185414031a621862184a743a764a5617587a382a3a27352738173507387a175a154a182a1a471a371a621 box27686_30_gram2543_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x763263417631649063b996b898b6b37663756175b783763286219840964086b963b996b898b661a5b7856475b3758173807387a184a1b7816471a621862176219840964096b898b6b58661a56475b175b783817380736352605287a185a184a164715031a621862176219840964084a7 box27686_30_gram2543_run32_eq (box27686_30_gram2543_run64_eq))

def box27686_30_gram2543 : Tree 12 := .close 88 0x763263417631649063b996b898b6b37663756175b783763286219840964086b963b996b898b661a5b7856475b3758173807387a184a1b7816471a621862176219840964096b898b6b58661a56475b175b783817380736352605287a185a184a164715031a621862176219840964084a7b58661a564755273817380736052853287a16471537185414031a621862184a743a764a5617587a382a3a27352738173507387a175a154a182a1a471a371a621
private theorem box27686_30_gram2543_checked : box27686_30_gram2543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2542_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2543_run (by decide +kernel)

private def box27686_30_gram2544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2542_right.bind (run row27686Orientation.signs 12 0x817387a195748173403184a743a787a387a175a154a1a371))).map Grid.toRows)
private def box27686_30_gram2544_run0 : Option (Grid 12) := box27686_30_gram2544_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2544_run0_eq : (box27686_30_gram2542_right.bind (run row27686Orientation.signs 12 0x817387a195748173403184a743a787a387a175a154a1a371)) = box27686_30_gram2544_run0 := by decide +kernel

private theorem box27686_30_gram2544_run : box27686_30_gram2542_right.bind (run row27686Orientation.signs 12 0x817387a195748173403184a743a787a387a175a154a1a371) = box27686_30_gram2544_run0 :=
  box27686_30_gram2544_run0_eq

private def box27686_30_gram2544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2544_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2544_left : Option (Grid 12) := box27686_30_gram2544_leftRows.map Grid.ofRows
private theorem box27686_30_gram2544_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2544_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram2544_left := by decide +kernel

private def box27686_30_gram2544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2544_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2544_right : Option (Grid 12) := box27686_30_gram2544_rightRows.map Grid.ofRows
private theorem box27686_30_gram2544_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2544_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram2544_right := by decide +kernel

private def box27686_30_gram2545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2544_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a2732173a07391439043a37143717031))).map Grid.toRows)
private def box27686_30_gram2545_run0 : Option (Grid 12) := box27686_30_gram2545_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2545_run0_eq : (box27686_30_gram2544_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a2732173a07391439043a37143717031)) = box27686_30_gram2545_run0 := by decide +kernel

private theorem box27686_30_gram2545_run : box27686_30_gram2544_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a2732173a07391439043a37143717031) = box27686_30_gram2545_run0 :=
  box27686_30_gram2545_run0_eq

def box27686_30_gram2545 : Tree 12 := .close 24 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a2732173a07391439043a37143717031
private theorem box27686_30_gram2545_checked : box27686_30_gram2545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2544_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2545_run (by decide +kernel)

private def box27686_30_gram2546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2544_right.bind (run row27686Orientation.signs 28 0xb265b593b28382735273b571b371b176b1756175b794b384b184957482a3b783a2739753954387a175a184a1a4715471a371537143717621))).map Grid.toRows)
private def box27686_30_gram2546_run0 : Option (Grid 12) := box27686_30_gram2546_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2546_run0_eq : (box27686_30_gram2544_right.bind (run row27686Orientation.signs 28 0xb265b593b28382735273b571b371b176b1756175b794b384b184957482a3b783a2739753954387a175a184a1a4715471a371537143717621)) = box27686_30_gram2546_run0 := by decide +kernel

private theorem box27686_30_gram2546_run : box27686_30_gram2544_right.bind (run row27686Orientation.signs 28 0xb265b593b28382735273b571b371b176b1756175b794b384b184957482a3b783a2739753954387a175a184a1a4715471a371537143717621) = box27686_30_gram2546_run0 :=
  box27686_30_gram2546_run0_eq

def box27686_30_gram2546 : Tree 12 := .close 28 0xb265b593b28382735273b571b371b176b1756175b794b384b184957482a3b783a2739753954387a175a184a1a4715471a371537143717621
private theorem box27686_30_gram2546_checked : box27686_30_gram2546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2544_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2546_run (by decide +kernel)

def box27686_30_gram2544 : Tree 12 := .split 12 0x817387a195748173403184a743a787a387a175a154a1a371 1 7 (-35352679045231) box27686_30_gram2545 box27686_30_gram2546
private theorem box27686_30_gram2544_checked : box27686_30_gram2544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2542_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2544_run box27686_30_gram2544_left_eq box27686_30_gram2544_right_eq box27686_30_gram2545_checked box27686_30_gram2546_checked

def box27686_30_gram2542 : Tree 12 := .split 39 0x61a58273a6217621321061a5a6212130321061a52173a62161a5a6212130321061a5a6212130321061a5a27321303210b7942173973121303210217391432130321043a787a32173a37143717031 1 10 (125308936066736) box27686_30_gram2543 box27686_30_gram2544
private theorem box27686_30_gram2542_checked : box27686_30_gram2542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2536_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2542_run box27686_30_gram2542_left_eq box27686_30_gram2542_right_eq box27686_30_gram2543_checked box27686_30_gram2544_checked

def box27686_30_gram2536 : Tree 12 := .split 3 0xa47153714371 3 7 (39405954205447) box27686_30_gram2537 box27686_30_gram2542
private theorem box27686_30_gram2536_checked : box27686_30_gram2536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2528_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2536_run box27686_30_gram2536_left_eq box27686_30_gram2536_right_eq box27686_30_gram2537_checked box27686_30_gram2542_checked

def box27686_30_gram2528 : Tree 12 := .split 1 0x7653 1 7 (-40828986136859) box27686_30_gram2529 box27686_30_gram2536
theorem box27686_30_gram2528_checked : box27686_30_gram2528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2527_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2528_run box27686_30_gram2528_left_eq box27686_30_gram2528_right_eq box27686_30_gram2529_checked box27686_30_gram2536_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

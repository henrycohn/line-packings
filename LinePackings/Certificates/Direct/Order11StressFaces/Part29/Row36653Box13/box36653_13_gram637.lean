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
private theorem box36653_13_gram637_run : box36653_13_gram583_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram583_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram583_right

private def box36653_13_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram583_right 0 0 0 5 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram637_left : Option (Grid 11) := box36653_13_gram637_leftRows.map Grid.ofRows
private theorem box36653_13_gram637_left_eq : splitChild? row36653Orientation.signs box36653_13_gram583_right 0 0 0 5 (175480232555112) false = box36653_13_gram637_left := by decide +kernel

private def box36653_13_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram583_right 0 0 0 5 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram637_right : Option (Grid 11) := box36653_13_gram637_rightRows.map Grid.ofRows
private theorem box36653_13_gram637_right_eq : splitChild? row36653Orientation.signs box36653_13_gram583_right 0 0 0 5 (175480232555112) true = box36653_13_gram637_right := by decide +kernel

private def box36653_13_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram637_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram638_run0 : Option (Grid 11) := box36653_13_gram638_run0Rows.map Grid.ofRows
private theorem box36653_13_gram638_run0_eq : (box36653_13_gram637_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram638_run0 := by decide +kernel

private theorem box36653_13_gram638_run : box36653_13_gram637_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram638_run0 :=
  box36653_13_gram638_run0_eq

private def box36653_13_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram638_run0 0 0 5 8 (-26946558760065) false).map Grid.toRows)
private def box36653_13_gram638_left : Option (Grid 11) := box36653_13_gram638_leftRows.map Grid.ofRows
private theorem box36653_13_gram638_left_eq : splitChild? row36653Orientation.signs box36653_13_gram638_run0 0 0 5 8 (-26946558760065) false = box36653_13_gram638_left := by decide +kernel

private def box36653_13_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram638_run0 0 0 5 8 (-26946558760065) true).map Grid.toRows)
private def box36653_13_gram638_right : Option (Grid 11) := box36653_13_gram638_rightRows.map Grid.ofRows
private theorem box36653_13_gram638_right_eq : splitChild? row36653Orientation.signs box36653_13_gram638_run0 0 0 5 8 (-26946558760065) true = box36653_13_gram638_right := by decide +kernel

private theorem box36653_13_gram639_run : box36653_13_gram638_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram638_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram638_left

private def box36653_13_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram638_left 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram639_left : Option (Grid 11) := box36653_13_gram639_leftRows.map Grid.ofRows
private theorem box36653_13_gram639_left_eq : splitChild? row36653Orientation.signs box36653_13_gram638_left 0 0 0 8 (125969007956762) false = box36653_13_gram639_left := by decide +kernel

private def box36653_13_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram638_left 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram639_right : Option (Grid 11) := box36653_13_gram639_rightRows.map Grid.ofRows
private theorem box36653_13_gram639_right_eq : splitChild? row36653Orientation.signs box36653_13_gram638_left 0 0 0 8 (125969007956762) true = box36653_13_gram639_right := by decide +kernel

private def box36653_13_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram639_left.bind (run row36653Orientation.signs 8 0x53a8a3844251438554a153804380531053a8a285a1854081318082508150))).map Grid.toRows)
private def box36653_13_gram640_run0 : Option (Grid 11) := box36653_13_gram640_run0Rows.map Grid.ofRows
private theorem box36653_13_gram640_run0_eq : (box36653_13_gram639_left.bind (run row36653Orientation.signs 8 0x53a8a3844251438554a153804380531053a8a285a1854081318082508150)) = box36653_13_gram640_run0 := by decide +kernel

private def box36653_13_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram640_run0.bind (run row36653Orientation.signs 7 0x53a8a3844251438554a153804380))).map Grid.toRows)
private def box36653_13_gram640_run8 : Option (Grid 11) := box36653_13_gram640_run8Rows.map Grid.ofRows
private theorem box36653_13_gram640_run8_eq : (box36653_13_gram640_run0.bind (run row36653Orientation.signs 7 0x53a8a3844251438554a153804380)) = box36653_13_gram640_run8 := by decide +kernel

private theorem box36653_13_gram640_run : box36653_13_gram639_left.bind (run row36653Orientation.signs 15 0x53a8a3844251438554a153804380531053a8a285a1854081318082508150) = box36653_13_gram640_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53a8a3844251438554a153804380531053a8a285a1854081318082508150 box36653_13_gram640_run0_eq (box36653_13_gram640_run8_eq)

private def box36653_13_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram640_run8 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram640_left : Option (Grid 11) := box36653_13_gram640_leftRows.map Grid.ofRows
private theorem box36653_13_gram640_left_eq : splitChild? row36653Orientation.signs box36653_13_gram640_run8 0 0 0 5 (163102426405524) false = box36653_13_gram640_left := by decide +kernel

private def box36653_13_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram640_run8 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram640_right : Option (Grid 11) := box36653_13_gram640_rightRows.map Grid.ofRows
private theorem box36653_13_gram640_right_eq : splitChild? row36653Orientation.signs box36653_13_gram640_run8 0 0 0 5 (163102426405524) true = box36653_13_gram640_right := by decide +kernel

private def box36653_13_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram640_left.bind (run row36653Orientation.signs 8 0xa421a1504286a085a08364536582a152a052a24182414231a340321053a84286a3854385a285a18564536582a052408153803180825081502150))).map Grid.toRows)
private def box36653_13_gram641_run0 : Option (Grid 11) := box36653_13_gram641_run0Rows.map Grid.ofRows
private theorem box36653_13_gram641_run0_eq : (box36653_13_gram640_left.bind (run row36653Orientation.signs 8 0xa421a1504286a085a08364536582a152a052a24182414231a340321053a84286a3854385a285a18564536582a052408153803180825081502150)) = box36653_13_gram641_run0 := by decide +kernel

private def box36653_13_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram641_run0.bind (run row36653Orientation.signs 8 0xa421a1504286a085a08364536582a152a052a24182414231a340321053a84286a3854385a285a1856453))).map Grid.toRows)
private def box36653_13_gram641_run8 : Option (Grid 11) := box36653_13_gram641_run8Rows.map Grid.ofRows
private theorem box36653_13_gram641_run8_eq : (box36653_13_gram641_run0.bind (run row36653Orientation.signs 8 0xa421a1504286a085a08364536582a152a052a24182414231a340321053a84286a3854385a285a1856453)) = box36653_13_gram641_run8 := by decide +kernel

private def box36653_13_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram641_run8.bind (run row36653Orientation.signs 8 0xa421a1504286a085a08364536582a152a052a24182414231a340))).map Grid.toRows)
private def box36653_13_gram641_run16 : Option (Grid 11) := box36653_13_gram641_run16Rows.map Grid.ofRows
private theorem box36653_13_gram641_run16_eq : (box36653_13_gram641_run8.bind (run row36653Orientation.signs 8 0xa421a1504286a085a08364536582a152a052a24182414231a340)) = box36653_13_gram641_run16 := by decide +kernel

private def box36653_13_gram641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram641_run16.bind (run row36653Orientation.signs 5 0xa421a1504286a085a083))).map Grid.toRows)
private def box36653_13_gram641_run24 : Option (Grid 11) := box36653_13_gram641_run24Rows.map Grid.ofRows
private theorem box36653_13_gram641_run24_eq : (box36653_13_gram641_run16.bind (run row36653Orientation.signs 5 0xa421a1504286a085a083)) = box36653_13_gram641_run24 := by decide +kernel

private theorem box36653_13_gram641_run : box36653_13_gram640_left.bind (run row36653Orientation.signs 29 0xa421a1504286a085a08364536582a152a052a24182414231a340321053a84286a3854385a285a18564536582a052408153803180825081502150) = box36653_13_gram641_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0xa421a1504286a085a08364536582a152a052a24182414231a340321053a84286a3854385a285a18564536582a052408153803180825081502150 box36653_13_gram641_run0_eq (run_from_eq row36653Orientation.signs 8 13 0xa421a1504286a085a08364536582a152a052a24182414231a340321053a84286a3854385a285a1856453 box36653_13_gram641_run8_eq (run_from_eq row36653Orientation.signs 8 5 0xa421a1504286a085a08364536582a152a052a24182414231a340 box36653_13_gram641_run16_eq (box36653_13_gram641_run24_eq)))

def box36653_13_gram641 : Tree 11 := .close 29 0xa421a1504286a085a08364536582a152a052a24182414231a340321053a84286a3854385a285a18564536582a052408153803180825081502150
private theorem box36653_13_gram641_checked : box36653_13_gram641.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram640_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram641_run (by decide +kernel)

private def box36653_13_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram640_right.bind (run row36653Orientation.signs 8 0x21a5a142a2414286645365828241428664536582824142866453658282414286645353a842313260a340a05254a14380a285a1856582408153803180825081502150))).map Grid.toRows)
private def box36653_13_gram642_run0 : Option (Grid 11) := box36653_13_gram642_run0Rows.map Grid.ofRows
private theorem box36653_13_gram642_run0_eq : (box36653_13_gram640_right.bind (run row36653Orientation.signs 8 0x21a5a142a2414286645365828241428664536582824142866453658282414286645353a842313260a340a05254a14380a285a1856582408153803180825081502150)) = box36653_13_gram642_run0 := by decide +kernel

private def box36653_13_gram642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram642_run0.bind (run row36653Orientation.signs 8 0x21a5a142a2414286645365828241428664536582824142866453658282414286645353a842313260a340a05254a14380a285))).map Grid.toRows)
private def box36653_13_gram642_run8 : Option (Grid 11) := box36653_13_gram642_run8Rows.map Grid.ofRows
private theorem box36653_13_gram642_run8_eq : (box36653_13_gram642_run0.bind (run row36653Orientation.signs 8 0x21a5a142a2414286645365828241428664536582824142866453658282414286645353a842313260a340a05254a14380a285)) = box36653_13_gram642_run8 := by decide +kernel

private def box36653_13_gram642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram642_run8.bind (run row36653Orientation.signs 8 0x21a5a142a24142866453658282414286645365828241428664536582824142866453))).map Grid.toRows)
private def box36653_13_gram642_run16 : Option (Grid 11) := box36653_13_gram642_run16Rows.map Grid.ofRows
private theorem box36653_13_gram642_run16_eq : (box36653_13_gram642_run8.bind (run row36653Orientation.signs 8 0x21a5a142a24142866453658282414286645365828241428664536582824142866453)) = box36653_13_gram642_run16 := by decide +kernel

private def box36653_13_gram642_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram642_run16.bind (run row36653Orientation.signs 8 0x21a5a142a241428664536582824142866453))).map Grid.toRows)
private def box36653_13_gram642_run24 : Option (Grid 11) := box36653_13_gram642_run24Rows.map Grid.ofRows
private theorem box36653_13_gram642_run24_eq : (box36653_13_gram642_run16.bind (run row36653Orientation.signs 8 0x21a5a142a241428664536582824142866453)) = box36653_13_gram642_run24 := by decide +kernel

private def box36653_13_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram642_run24.bind (run row36653Orientation.signs 1 0x21a5))).map Grid.toRows)
private def box36653_13_gram642_run32 : Option (Grid 11) := box36653_13_gram642_run32Rows.map Grid.ofRows
private theorem box36653_13_gram642_run32_eq : (box36653_13_gram642_run24.bind (run row36653Orientation.signs 1 0x21a5)) = box36653_13_gram642_run32 := by decide +kernel

private theorem box36653_13_gram642_run : box36653_13_gram640_right.bind (run row36653Orientation.signs 33 0x21a5a142a2414286645365828241428664536582824142866453658282414286645353a842313260a340a05254a14380a285a1856582408153803180825081502150) = box36653_13_gram642_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x21a5a142a2414286645365828241428664536582824142866453658282414286645353a842313260a340a05254a14380a285a1856582408153803180825081502150 box36653_13_gram642_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x21a5a142a2414286645365828241428664536582824142866453658282414286645353a842313260a340a05254a14380a285 box36653_13_gram642_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x21a5a142a24142866453658282414286645365828241428664536582824142866453 box36653_13_gram642_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x21a5a142a241428664536582824142866453 box36653_13_gram642_run24_eq (box36653_13_gram642_run32_eq))))

def box36653_13_gram642 : Tree 11 := .close 33 0x21a5a142a2414286645365828241428664536582824142866453658282414286645353a842313260a340a05254a14380a285a1856582408153803180825081502150
private theorem box36653_13_gram642_checked : box36653_13_gram642.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram640_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram642_run (by decide +kernel)

def box36653_13_gram640 : Tree 11 := .split 15 0x53a8a3844251438554a153804380531053a8a285a1854081318082508150 0 5 (163102426405524) box36653_13_gram641 box36653_13_gram642
private theorem box36653_13_gram640_checked : box36653_13_gram640.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram639_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram640_run box36653_13_gram640_left_eq box36653_13_gram640_right_eq box36653_13_gram641_checked box36653_13_gram642_checked

private def box36653_13_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram639_right.bind (run row36653Orientation.signs 6 0x43805320321053a840833180))).map Grid.toRows)
private def box36653_13_gram643_run0 : Option (Grid 11) := box36653_13_gram643_run0Rows.map Grid.ofRows
private theorem box36653_13_gram643_run0_eq : (box36653_13_gram639_right.bind (run row36653Orientation.signs 6 0x43805320321053a840833180)) = box36653_13_gram643_run0 := by decide +kernel

private theorem box36653_13_gram643_run : box36653_13_gram639_right.bind (run row36653Orientation.signs 6 0x43805320321053a840833180) = box36653_13_gram643_run0 :=
  box36653_13_gram643_run0_eq

private def box36653_13_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram643_run0 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram643_left : Option (Grid 11) := box36653_13_gram643_leftRows.map Grid.ofRows
private theorem box36653_13_gram643_left_eq : splitChild? row36653Orientation.signs box36653_13_gram643_run0 0 0 0 5 (163102426405524) false = box36653_13_gram643_left := by decide +kernel

private def box36653_13_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram643_run0 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram643_right : Option (Grid 11) := box36653_13_gram643_rightRows.map Grid.ofRows
private theorem box36653_13_gram643_right_eq : splitChild? row36653Orientation.signs box36653_13_gram643_run0 0 0 0 5 (163102426405524) true = box36653_13_gram643_right := by decide +kernel

private def box36653_13_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram643_left.bind (run row36653Orientation.signs 8 0x4286645353a8a3404385a083a05254a1421053a8a385a285a185658240815380825081502150))).map Grid.toRows)
private def box36653_13_gram644_run0 : Option (Grid 11) := box36653_13_gram644_run0Rows.map Grid.ofRows
private theorem box36653_13_gram644_run0_eq : (box36653_13_gram643_left.bind (run row36653Orientation.signs 8 0x4286645353a8a3404385a083a05254a1421053a8a385a285a185658240815380825081502150)) = box36653_13_gram644_run0 := by decide +kernel

private def box36653_13_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram644_run0.bind (run row36653Orientation.signs 8 0x4286645353a8a3404385a083a05254a1421053a8a385))).map Grid.toRows)
private def box36653_13_gram644_run8 : Option (Grid 11) := box36653_13_gram644_run8Rows.map Grid.ofRows
private theorem box36653_13_gram644_run8_eq : (box36653_13_gram644_run0.bind (run row36653Orientation.signs 8 0x4286645353a8a3404385a083a05254a1421053a8a385)) = box36653_13_gram644_run8 := by decide +kernel

private def box36653_13_gram644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram644_run8.bind (run row36653Orientation.signs 3 0x4286645353a8))).map Grid.toRows)
private def box36653_13_gram644_run16 : Option (Grid 11) := box36653_13_gram644_run16Rows.map Grid.ofRows
private theorem box36653_13_gram644_run16_eq : (box36653_13_gram644_run8.bind (run row36653Orientation.signs 3 0x4286645353a8)) = box36653_13_gram644_run16 := by decide +kernel

private theorem box36653_13_gram644_run : box36653_13_gram643_left.bind (run row36653Orientation.signs 19 0x4286645353a8a3404385a083a05254a1421053a8a385a285a185658240815380825081502150) = box36653_13_gram644_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4286645353a8a3404385a083a05254a1421053a8a385a285a185658240815380825081502150 box36653_13_gram644_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x4286645353a8a3404385a083a05254a1421053a8a385 box36653_13_gram644_run8_eq (box36653_13_gram644_run16_eq))

private def box36653_13_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram644_run16 0 0 0 8 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram644_left : Option (Grid 11) := box36653_13_gram644_leftRows.map Grid.ofRows
private theorem box36653_13_gram644_left_eq : splitChild? row36653Orientation.signs box36653_13_gram644_run16 0 0 0 8 (138346814106349) false = box36653_13_gram644_left := by decide +kernel

private def box36653_13_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram644_run16 0 0 0 8 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram644_right : Option (Grid 11) := box36653_13_gram644_rightRows.map Grid.ofRows
private theorem box36653_13_gram644_right_eq : splitChild? row36653Orientation.signs box36653_13_gram644_run16 0 0 0 8 (138346814106349) true = box36653_13_gram644_right := by decide +kernel

private def box36653_13_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram644_left.bind (run row36653Orientation.signs 8 0x43213210428643856453658254314380318082508150))).map Grid.toRows)
private def box36653_13_gram645_run0 : Option (Grid 11) := box36653_13_gram645_run0Rows.map Grid.ofRows
private theorem box36653_13_gram645_run0_eq : (box36653_13_gram644_left.bind (run row36653Orientation.signs 8 0x43213210428643856453658254314380318082508150)) = box36653_13_gram645_run0 := by decide +kernel

private def box36653_13_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram645_run0.bind (run row36653Orientation.signs 3 0x432132104286))).map Grid.toRows)
private def box36653_13_gram645_run8 : Option (Grid 11) := box36653_13_gram645_run8Rows.map Grid.ofRows
private theorem box36653_13_gram645_run8_eq : (box36653_13_gram645_run0.bind (run row36653Orientation.signs 3 0x432132104286)) = box36653_13_gram645_run8 := by decide +kernel

private theorem box36653_13_gram645_run : box36653_13_gram644_left.bind (run row36653Orientation.signs 11 0x43213210428643856453658254314380318082508150) = box36653_13_gram645_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x43213210428643856453658254314380318082508150 box36653_13_gram645_run0_eq (box36653_13_gram645_run8_eq)

def box36653_13_gram645 : Tree 11 := .close 11 0x43213210428643856453658254314380318082508150
private theorem box36653_13_gram645_checked : box36653_13_gram645.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram644_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram645_run (by decide +kernel)

private def box36653_13_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram644_right.bind (run row36653Orientation.signs 8 0x4321324032104286438564535482408182415431423153804380318082508150))).map Grid.toRows)
private def box36653_13_gram646_run0 : Option (Grid 11) := box36653_13_gram646_run0Rows.map Grid.ofRows
private theorem box36653_13_gram646_run0_eq : (box36653_13_gram644_right.bind (run row36653Orientation.signs 8 0x4321324032104286438564535482408182415431423153804380318082508150)) = box36653_13_gram646_run0 := by decide +kernel

private def box36653_13_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram646_run0.bind (run row36653Orientation.signs 8 0x43213240321042864385645354824081))).map Grid.toRows)
private def box36653_13_gram646_run8 : Option (Grid 11) := box36653_13_gram646_run8Rows.map Grid.ofRows
private theorem box36653_13_gram646_run8_eq : (box36653_13_gram646_run0.bind (run row36653Orientation.signs 8 0x43213240321042864385645354824081)) = box36653_13_gram646_run8 := by decide +kernel

private theorem box36653_13_gram646_run : box36653_13_gram644_right.bind (run row36653Orientation.signs 16 0x4321324032104286438564535482408182415431423153804380318082508150) = box36653_13_gram646_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4321324032104286438564535482408182415431423153804380318082508150 box36653_13_gram646_run0_eq (box36653_13_gram646_run8_eq)

def box36653_13_gram646 : Tree 11 := .close 16 0x4321324032104286438564535482408182415431423153804380318082508150
private theorem box36653_13_gram646_checked : box36653_13_gram646.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram644_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram646_run (by decide +kernel)

def box36653_13_gram644 : Tree 11 := .split 19 0x4286645353a8a3404385a083a05254a1421053a8a385a285a185658240815380825081502150 0 8 (138346814106349) box36653_13_gram645 box36653_13_gram646
private theorem box36653_13_gram644_checked : box36653_13_gram644.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram643_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram644_run box36653_13_gram644_left_eq box36653_13_gram644_right_eq box36653_13_gram645_checked box36653_13_gram646_checked

private def box36653_13_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram643_right.bind (run row36653Orientation.signs 6 0x53a8a3844380421040512150))).map Grid.toRows)
private def box36653_13_gram647_run0 : Option (Grid 11) := box36653_13_gram647_run0Rows.map Grid.ofRows
private theorem box36653_13_gram647_run0_eq : (box36653_13_gram643_right.bind (run row36653Orientation.signs 6 0x53a8a3844380421040512150)) = box36653_13_gram647_run0 := by decide +kernel

private theorem box36653_13_gram647_run : box36653_13_gram643_right.bind (run row36653Orientation.signs 6 0x53a8a3844380421040512150) = box36653_13_gram647_run0 :=
  box36653_13_gram647_run0_eq

private def box36653_13_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram647_run0 0 0 0 8 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram647_left : Option (Grid 11) := box36653_13_gram647_leftRows.map Grid.ofRows
private theorem box36653_13_gram647_left_eq : splitChild? row36653Orientation.signs box36653_13_gram647_run0 0 0 0 8 (138346814106349) false = box36653_13_gram647_left := by decide +kernel

private def box36653_13_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram647_run0 0 0 0 8 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram647_right : Option (Grid 11) := box36653_13_gram647_rightRows.map Grid.ofRows
private theorem box36653_13_gram647_right_eq : splitChild? row36653Orientation.signs box36653_13_gram647_run0 0 0 0 8 (138346814106349) true = box36653_13_gram647_right := by decide +kernel

private def box36653_13_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram647_left.bind (run row36653Orientation.signs 8 0xa152a142a2414286a285a185645365825431423153804380318082508150))).map Grid.toRows)
private def box36653_13_gram648_run0 : Option (Grid 11) := box36653_13_gram648_run0Rows.map Grid.ofRows
private theorem box36653_13_gram648_run0_eq : (box36653_13_gram647_left.bind (run row36653Orientation.signs 8 0xa152a142a2414286a285a185645365825431423153804380318082508150)) = box36653_13_gram648_run0 := by decide +kernel

private def box36653_13_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram648_run0.bind (run row36653Orientation.signs 7 0xa152a142a2414286a285a1856453))).map Grid.toRows)
private def box36653_13_gram648_run8 : Option (Grid 11) := box36653_13_gram648_run8Rows.map Grid.ofRows
private theorem box36653_13_gram648_run8_eq : (box36653_13_gram648_run0.bind (run row36653Orientation.signs 7 0xa152a142a2414286a285a1856453)) = box36653_13_gram648_run8 := by decide +kernel

private theorem box36653_13_gram648_run : box36653_13_gram647_left.bind (run row36653Orientation.signs 15 0xa152a142a2414286a285a185645365825431423153804380318082508150) = box36653_13_gram648_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa152a142a2414286a285a185645365825431423153804380318082508150 box36653_13_gram648_run0_eq (box36653_13_gram648_run8_eq)

def box36653_13_gram648 : Tree 11 := .close 15 0xa152a142a2414286a285a185645365825431423153804380318082508150
private theorem box36653_13_gram648_checked : box36653_13_gram648.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram647_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram648_run (by decide +kernel)

private def box36653_13_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram647_right.bind (run row36653Orientation.signs 8 0x65436582824154314231432153a842864385a35464536582543153804380318082508150))).map Grid.toRows)
private def box36653_13_gram649_run0 : Option (Grid 11) := box36653_13_gram649_run0Rows.map Grid.ofRows
private theorem box36653_13_gram649_run0_eq : (box36653_13_gram647_right.bind (run row36653Orientation.signs 8 0x65436582824154314231432153a842864385a35464536582543153804380318082508150)) = box36653_13_gram649_run0 := by decide +kernel

private def box36653_13_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram649_run0.bind (run row36653Orientation.signs 8 0x65436582824154314231432153a842864385a354))).map Grid.toRows)
private def box36653_13_gram649_run8 : Option (Grid 11) := box36653_13_gram649_run8Rows.map Grid.ofRows
private theorem box36653_13_gram649_run8_eq : (box36653_13_gram649_run0.bind (run row36653Orientation.signs 8 0x65436582824154314231432153a842864385a354)) = box36653_13_gram649_run8 := by decide +kernel

private def box36653_13_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram649_run8.bind (run row36653Orientation.signs 2 0x65436582))).map Grid.toRows)
private def box36653_13_gram649_run16 : Option (Grid 11) := box36653_13_gram649_run16Rows.map Grid.ofRows
private theorem box36653_13_gram649_run16_eq : (box36653_13_gram649_run8.bind (run row36653Orientation.signs 2 0x65436582)) = box36653_13_gram649_run16 := by decide +kernel

private theorem box36653_13_gram649_run : box36653_13_gram647_right.bind (run row36653Orientation.signs 18 0x65436582824154314231432153a842864385a35464536582543153804380318082508150) = box36653_13_gram649_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x65436582824154314231432153a842864385a35464536582543153804380318082508150 box36653_13_gram649_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x65436582824154314231432153a842864385a354 box36653_13_gram649_run8_eq (box36653_13_gram649_run16_eq))

def box36653_13_gram649 : Tree 11 := .close 18 0x65436582824154314231432153a842864385a35464536582543153804380318082508150
private theorem box36653_13_gram649_checked : box36653_13_gram649.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram647_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram649_run (by decide +kernel)

def box36653_13_gram647 : Tree 11 := .split 6 0x53a8a3844380421040512150 0 8 (138346814106349) box36653_13_gram648 box36653_13_gram649
private theorem box36653_13_gram647_checked : box36653_13_gram647.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram643_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram647_run box36653_13_gram647_left_eq box36653_13_gram647_right_eq box36653_13_gram648_checked box36653_13_gram649_checked

def box36653_13_gram643 : Tree 11 := .split 6 0x43805320321053a840833180 0 5 (163102426405524) box36653_13_gram644 box36653_13_gram647
private theorem box36653_13_gram643_checked : box36653_13_gram643.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram639_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram643_run box36653_13_gram643_left_eq box36653_13_gram643_right_eq box36653_13_gram644_checked box36653_13_gram647_checked

def box36653_13_gram639 : Tree 11 := .split 0 0x0 0 8 (125969007956762) box36653_13_gram640 box36653_13_gram643
private theorem box36653_13_gram639_checked : box36653_13_gram639.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram638_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram639_run box36653_13_gram639_left_eq box36653_13_gram639_right_eq box36653_13_gram640_checked box36653_13_gram643_checked

private def box36653_13_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram638_right.bind (run row36653Orientation.signs 8 0x6184645353406520531060434380405154a88150))).map Grid.toRows)
private def box36653_13_gram650_run0 : Option (Grid 11) := box36653_13_gram650_run0Rows.map Grid.ofRows
private theorem box36653_13_gram650_run0_eq : (box36653_13_gram638_right.bind (run row36653Orientation.signs 8 0x6184645353406520531060434380405154a88150)) = box36653_13_gram650_run0 := by decide +kernel

private def box36653_13_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram650_run0.bind (run row36653Orientation.signs 2 0x61846453))).map Grid.toRows)
private def box36653_13_gram650_run8 : Option (Grid 11) := box36653_13_gram650_run8Rows.map Grid.ofRows
private theorem box36653_13_gram650_run8_eq : (box36653_13_gram650_run0.bind (run row36653Orientation.signs 2 0x61846453)) = box36653_13_gram650_run8 := by decide +kernel

private theorem box36653_13_gram650_run : box36653_13_gram638_right.bind (run row36653Orientation.signs 10 0x6184645353406520531060434380405154a88150) = box36653_13_gram650_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6184645353406520531060434380405154a88150 box36653_13_gram650_run0_eq (box36653_13_gram650_run8_eq)

private def box36653_13_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram650_run8 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram650_left : Option (Grid 11) := box36653_13_gram650_leftRows.map Grid.ofRows
private theorem box36653_13_gram650_left_eq : splitChild? row36653Orientation.signs box36653_13_gram650_run8 0 0 0 8 (125969007956762) false = box36653_13_gram650_left := by decide +kernel

private def box36653_13_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram650_run8 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram650_right : Option (Grid 11) := box36653_13_gram650_rightRows.map Grid.ofRows
private theorem box36653_13_gram650_right_eq : splitChild? row36653Orientation.signs box36653_13_gram650_run8 0 0 0 8 (125969007956762) true = box36653_13_gram650_right := by decide +kernel

private def box36653_13_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram650_left.bind (run row36653Orientation.signs 8 0x42104263406360524051324054204286648564536543538043808250))).map Grid.toRows)
private def box36653_13_gram651_run0 : Option (Grid 11) := box36653_13_gram651_run0Rows.map Grid.ofRows
private theorem box36653_13_gram651_run0_eq : (box36653_13_gram650_left.bind (run row36653Orientation.signs 8 0x42104263406360524051324054204286648564536543538043808250)) = box36653_13_gram651_run0 := by decide +kernel

private def box36653_13_gram651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram651_run0.bind (run row36653Orientation.signs 6 0x421042634063605240513240))).map Grid.toRows)
private def box36653_13_gram651_run8 : Option (Grid 11) := box36653_13_gram651_run8Rows.map Grid.ofRows
private theorem box36653_13_gram651_run8_eq : (box36653_13_gram651_run0.bind (run row36653Orientation.signs 6 0x421042634063605240513240)) = box36653_13_gram651_run8 := by decide +kernel

private theorem box36653_13_gram651_run : box36653_13_gram650_left.bind (run row36653Orientation.signs 14 0x42104263406360524051324054204286648564536543538043808250) = box36653_13_gram651_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x42104263406360524051324054204286648564536543538043808250 box36653_13_gram651_run0_eq (box36653_13_gram651_run8_eq)

def box36653_13_gram651 : Tree 11 := .close 14 0x42104263406360524051324054204286648564536543538043808250
private theorem box36653_13_gram651_checked : box36653_13_gram651.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram650_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram651_run (by decide +kernel)

private def box36653_13_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram650_right.bind (run row36653Orientation.signs 8 0x60323261605163213240314065206120421042866083645361436043438031808250))).map Grid.toRows)
private def box36653_13_gram652_run0 : Option (Grid 11) := box36653_13_gram652_run0Rows.map Grid.ofRows
private theorem box36653_13_gram652_run0_eq : (box36653_13_gram650_right.bind (run row36653Orientation.signs 8 0x60323261605163213240314065206120421042866083645361436043438031808250)) = box36653_13_gram652_run0 := by decide +kernel

private def box36653_13_gram652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram652_run0.bind (run row36653Orientation.signs 8 0x603232616051632132403140652061204210))).map Grid.toRows)
private def box36653_13_gram652_run8 : Option (Grid 11) := box36653_13_gram652_run8Rows.map Grid.ofRows
private theorem box36653_13_gram652_run8_eq : (box36653_13_gram652_run0.bind (run row36653Orientation.signs 8 0x603232616051632132403140652061204210)) = box36653_13_gram652_run8 := by decide +kernel

private def box36653_13_gram652_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram652_run8.bind (run row36653Orientation.signs 1 0x6032))).map Grid.toRows)
private def box36653_13_gram652_run16 : Option (Grid 11) := box36653_13_gram652_run16Rows.map Grid.ofRows
private theorem box36653_13_gram652_run16_eq : (box36653_13_gram652_run8.bind (run row36653Orientation.signs 1 0x6032)) = box36653_13_gram652_run16 := by decide +kernel

private theorem box36653_13_gram652_run : box36653_13_gram650_right.bind (run row36653Orientation.signs 17 0x60323261605163213240314065206120421042866083645361436043438031808250) = box36653_13_gram652_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x60323261605163213240314065206120421042866083645361436043438031808250 box36653_13_gram652_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x603232616051632132403140652061204210 box36653_13_gram652_run8_eq (box36653_13_gram652_run16_eq))

def box36653_13_gram652 : Tree 11 := .close 17 0x60323261605163213240314065206120421042866083645361436043438031808250
private theorem box36653_13_gram652_checked : box36653_13_gram652.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram650_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram652_run (by decide +kernel)

def box36653_13_gram650 : Tree 11 := .split 10 0x6184645353406520531060434380405154a88150 0 8 (125969007956762) box36653_13_gram651 box36653_13_gram652
private theorem box36653_13_gram650_checked : box36653_13_gram650.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram638_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram650_run box36653_13_gram650_left_eq box36653_13_gram650_right_eq box36653_13_gram651_checked box36653_13_gram652_checked

def box36653_13_gram638 : Tree 11 := .split 1 0x2150 5 8 (-26946558760065) box36653_13_gram639 box36653_13_gram650
private theorem box36653_13_gram638_checked : box36653_13_gram638.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram637_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram638_run box36653_13_gram638_left_eq box36653_13_gram638_right_eq box36653_13_gram639_checked box36653_13_gram650_checked

private def box36653_13_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram637_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram653_run0 : Option (Grid 11) := box36653_13_gram653_run0Rows.map Grid.ofRows
private theorem box36653_13_gram653_run0_eq : (box36653_13_gram637_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram653_run0 := by decide +kernel

private theorem box36653_13_gram653_run : box36653_13_gram637_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram653_run0 :=
  box36653_13_gram653_run0_eq

private def box36653_13_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram653_run0 0 0 5 8 (-26946558760065) false).map Grid.toRows)
private def box36653_13_gram653_left : Option (Grid 11) := box36653_13_gram653_leftRows.map Grid.ofRows
private theorem box36653_13_gram653_left_eq : splitChild? row36653Orientation.signs box36653_13_gram653_run0 0 0 5 8 (-26946558760065) false = box36653_13_gram653_left := by decide +kernel

private def box36653_13_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram653_run0 0 0 5 8 (-26946558760065) true).map Grid.toRows)
private def box36653_13_gram653_right : Option (Grid 11) := box36653_13_gram653_rightRows.map Grid.ofRows
private theorem box36653_13_gram653_right_eq : splitChild? row36653Orientation.signs box36653_13_gram653_run0 0 0 5 8 (-26946558760065) true = box36653_13_gram653_right := by decide +kernel

private theorem box36653_13_gram654_run : box36653_13_gram653_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram653_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram653_left

private def box36653_13_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram653_left 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram654_left : Option (Grid 11) := box36653_13_gram654_leftRows.map Grid.ofRows
private theorem box36653_13_gram654_left_eq : splitChild? row36653Orientation.signs box36653_13_gram653_left 0 0 0 8 (125969007956762) false = box36653_13_gram654_left := by decide +kernel

private def box36653_13_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram653_left 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram654_right : Option (Grid 11) := box36653_13_gram654_rightRows.map Grid.ofRows
private theorem box36653_13_gram654_right_eq : splitChild? row36653Orientation.signs box36653_13_gram653_left 0 0 0 8 (125969007956762) true = box36653_13_gram654_right := by decide +kernel

private theorem box36653_13_gram655_run : box36653_13_gram654_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram654_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram654_left

private def box36653_13_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram654_left 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram655_left : Option (Grid 11) := box36653_13_gram655_leftRows.map Grid.ofRows
private theorem box36653_13_gram655_left_eq : splitChild? row36653Orientation.signs box36653_13_gram654_left 0 0 0 5 (187858038704699) false = box36653_13_gram655_left := by decide +kernel

private def box36653_13_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram654_left 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram655_right : Option (Grid 11) := box36653_13_gram655_rightRows.map Grid.ofRows
private theorem box36653_13_gram655_right_eq : splitChild? row36653Orientation.signs box36653_13_gram654_left 0 0 0 5 (187858038704699) true = box36653_13_gram655_right := by decide +kernel

private def box36653_13_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram655_left.bind (run row36653Orientation.signs 8 0x4231a3844380531042104081318081502150))).map Grid.toRows)
private def box36653_13_gram656_run0 : Option (Grid 11) := box36653_13_gram656_run0Rows.map Grid.ofRows
private theorem box36653_13_gram656_run0_eq : (box36653_13_gram655_left.bind (run row36653Orientation.signs 8 0x4231a3844380531042104081318081502150)) = box36653_13_gram656_run0 := by decide +kernel

private def box36653_13_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram656_run0.bind (run row36653Orientation.signs 1 0x4231))).map Grid.toRows)
private def box36653_13_gram656_run8 : Option (Grid 11) := box36653_13_gram656_run8Rows.map Grid.ofRows
private theorem box36653_13_gram656_run8_eq : (box36653_13_gram656_run0.bind (run row36653Orientation.signs 1 0x4231)) = box36653_13_gram656_run8 := by decide +kernel

private theorem box36653_13_gram656_run : box36653_13_gram655_left.bind (run row36653Orientation.signs 9 0x4231a3844380531042104081318081502150) = box36653_13_gram656_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x4231a3844380531042104081318081502150 box36653_13_gram656_run0_eq (box36653_13_gram656_run8_eq)

private def box36653_13_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram656_run8 0 0 5 8 (-39324364909653) false).map Grid.toRows)
private def box36653_13_gram656_left : Option (Grid 11) := box36653_13_gram656_leftRows.map Grid.ofRows
private theorem box36653_13_gram656_left_eq : splitChild? row36653Orientation.signs box36653_13_gram656_run8 0 0 5 8 (-39324364909653) false = box36653_13_gram656_left := by decide +kernel

private def box36653_13_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram656_run8 0 0 5 8 (-39324364909653) true).map Grid.toRows)
private def box36653_13_gram656_right : Option (Grid 11) := box36653_13_gram656_rightRows.map Grid.ofRows
private theorem box36653_13_gram656_right_eq : splitChild? row36653Orientation.signs box36653_13_gram656_run8 0 0 5 8 (-39324364909653) true = box36653_13_gram656_right := by decide +kernel

private def box36653_13_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram656_left.bind (run row36653Orientation.signs 8 0xa152a14242a14251a2414286546364536582824153a84286645365828241a3404286a0856453a05254a153a8a285a185658253808250))).map Grid.toRows)
private def box36653_13_gram657_run0 : Option (Grid 11) := box36653_13_gram657_run0Rows.map Grid.ofRows
private theorem box36653_13_gram657_run0_eq : (box36653_13_gram656_left.bind (run row36653Orientation.signs 8 0xa152a14242a14251a2414286546364536582824153a84286645365828241a3404286a0856453a05254a153a8a285a185658253808250)) = box36653_13_gram657_run0 := by decide +kernel

private def box36653_13_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram657_run0.bind (run row36653Orientation.signs 8 0xa152a14242a14251a2414286546364536582824153a84286645365828241a3404286a0856453))).map Grid.toRows)
private def box36653_13_gram657_run8 : Option (Grid 11) := box36653_13_gram657_run8Rows.map Grid.ofRows
private theorem box36653_13_gram657_run8_eq : (box36653_13_gram657_run0.bind (run row36653Orientation.signs 8 0xa152a14242a14251a2414286546364536582824153a84286645365828241a3404286a0856453)) = box36653_13_gram657_run8 := by decide +kernel

private def box36653_13_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram657_run8.bind (run row36653Orientation.signs 8 0xa152a14242a14251a2414286546364536582824153a8))).map Grid.toRows)
private def box36653_13_gram657_run16 : Option (Grid 11) := box36653_13_gram657_run16Rows.map Grid.ofRows
private theorem box36653_13_gram657_run16_eq : (box36653_13_gram657_run8.bind (run row36653Orientation.signs 8 0xa152a14242a14251a2414286546364536582824153a8)) = box36653_13_gram657_run16 := by decide +kernel

private def box36653_13_gram657_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram657_run16.bind (run row36653Orientation.signs 3 0xa152a14242a1))).map Grid.toRows)
private def box36653_13_gram657_run24 : Option (Grid 11) := box36653_13_gram657_run24Rows.map Grid.ofRows
private theorem box36653_13_gram657_run24_eq : (box36653_13_gram657_run16.bind (run row36653Orientation.signs 3 0xa152a14242a1)) = box36653_13_gram657_run24 := by decide +kernel

private theorem box36653_13_gram657_run : box36653_13_gram656_left.bind (run row36653Orientation.signs 27 0xa152a14242a14251a2414286546364536582824153a84286645365828241a3404286a0856453a05254a153a8a285a185658253808250) = box36653_13_gram657_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0xa152a14242a14251a2414286546364536582824153a84286645365828241a3404286a0856453a05254a153a8a285a185658253808250 box36653_13_gram657_run0_eq (run_from_eq row36653Orientation.signs 8 11 0xa152a14242a14251a2414286546364536582824153a84286645365828241a3404286a0856453 box36653_13_gram657_run8_eq (run_from_eq row36653Orientation.signs 8 3 0xa152a14242a14251a2414286546364536582824153a8 box36653_13_gram657_run16_eq (box36653_13_gram657_run24_eq)))

def box36653_13_gram657 : Tree 11 := .close 27 0xa152a14242a14251a2414286546364536582824153a84286645365828241a3404286a0856453a05254a153a8a285a185658253808250
private theorem box36653_13_gram657_checked : box36653_13_gram657.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram656_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram657_run (by decide +kernel)

private def box36653_13_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram656_right.bind (run row36653Orientation.signs 8 0x43214380324042866453658240518241423154a8428643856453658253808250))).map Grid.toRows)
private def box36653_13_gram658_run0 : Option (Grid 11) := box36653_13_gram658_run0Rows.map Grid.ofRows
private theorem box36653_13_gram658_run0_eq : (box36653_13_gram656_right.bind (run row36653Orientation.signs 8 0x43214380324042866453658240518241423154a8428643856453658253808250)) = box36653_13_gram658_run0 := by decide +kernel

private def box36653_13_gram658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram658_run0.bind (run row36653Orientation.signs 8 0x43214380324042866453658240518241))).map Grid.toRows)
private def box36653_13_gram658_run8 : Option (Grid 11) := box36653_13_gram658_run8Rows.map Grid.ofRows
private theorem box36653_13_gram658_run8_eq : (box36653_13_gram658_run0.bind (run row36653Orientation.signs 8 0x43214380324042866453658240518241)) = box36653_13_gram658_run8 := by decide +kernel

private theorem box36653_13_gram658_run : box36653_13_gram656_right.bind (run row36653Orientation.signs 16 0x43214380324042866453658240518241423154a8428643856453658253808250) = box36653_13_gram658_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x43214380324042866453658240518241423154a8428643856453658253808250 box36653_13_gram658_run0_eq (box36653_13_gram658_run8_eq)

def box36653_13_gram658 : Tree 11 := .close 16 0x43214380324042866453658240518241423154a8428643856453658253808250
private theorem box36653_13_gram658_checked : box36653_13_gram658.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram656_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram658_run (by decide +kernel)

def box36653_13_gram656 : Tree 11 := .split 9 0x4231a3844380531042104081318081502150 5 8 (-39324364909653) box36653_13_gram657 box36653_13_gram658
private theorem box36653_13_gram656_checked : box36653_13_gram656.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram655_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram656_run box36653_13_gram656_left_eq box36653_13_gram656_right_eq box36653_13_gram657_checked box36653_13_gram658_checked

private def box36653_13_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram655_right.bind (run row36653Orientation.signs 7 0x4380531042514051318081502150))).map Grid.toRows)
private def box36653_13_gram659_run0 : Option (Grid 11) := box36653_13_gram659_run0Rows.map Grid.ofRows
private theorem box36653_13_gram659_run0_eq : (box36653_13_gram655_right.bind (run row36653Orientation.signs 7 0x4380531042514051318081502150)) = box36653_13_gram659_run0 := by decide +kernel

private theorem box36653_13_gram659_run : box36653_13_gram655_right.bind (run row36653Orientation.signs 7 0x4380531042514051318081502150) = box36653_13_gram659_run0 :=
  box36653_13_gram659_run0_eq

private def box36653_13_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram659_run0 0 0 5 8 (-39324364909653) false).map Grid.toRows)
private def box36653_13_gram659_left : Option (Grid 11) := box36653_13_gram659_leftRows.map Grid.ofRows
private theorem box36653_13_gram659_left_eq : splitChild? row36653Orientation.signs box36653_13_gram659_run0 0 0 5 8 (-39324364909653) false = box36653_13_gram659_left := by decide +kernel

private def box36653_13_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram659_run0 0 0 5 8 (-39324364909653) true).map Grid.toRows)
private def box36653_13_gram659_right : Option (Grid 11) := box36653_13_gram659_rightRows.map Grid.ofRows
private theorem box36653_13_gram659_right_eq : splitChild? row36653Orientation.signs box36653_13_gram659_run0 0 0 5 8 (-39324364909653) true = box36653_13_gram659_right := by decide +kernel

private theorem box36653_13_gram660_run : box36653_13_gram659_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram659_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram659_left

private def box36653_13_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram659_left 0 0 0 8 (113591201807175) false).map Grid.toRows)
private def box36653_13_gram660_left : Option (Grid 11) := box36653_13_gram660_leftRows.map Grid.ofRows
private theorem box36653_13_gram660_left_eq : splitChild? row36653Orientation.signs box36653_13_gram659_left 0 0 0 8 (113591201807175) false = box36653_13_gram660_left := by decide +kernel

private def box36653_13_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram659_left 0 0 0 8 (113591201807175) true).map Grid.toRows)
private def box36653_13_gram660_right : Option (Grid 11) := box36653_13_gram660_rightRows.map Grid.ofRows
private theorem box36653_13_gram660_right_eq : splitChild? row36653Orientation.signs box36653_13_gram659_left 0 0 0 8 (113591201807175) true = box36653_13_gram660_right := by decide +kernel

private def box36653_13_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram660_left.bind (run row36653Orientation.signs 8 0x42515431432143805420428654636453658240815380318082508150))).map Grid.toRows)
private def box36653_13_gram661_run0 : Option (Grid 11) := box36653_13_gram661_run0Rows.map Grid.ofRows
private theorem box36653_13_gram661_run0_eq : (box36653_13_gram660_left.bind (run row36653Orientation.signs 8 0x42515431432143805420428654636453658240815380318082508150)) = box36653_13_gram661_run0 := by decide +kernel

private def box36653_13_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram661_run0.bind (run row36653Orientation.signs 6 0x425154314321438054204286))).map Grid.toRows)
private def box36653_13_gram661_run8 : Option (Grid 11) := box36653_13_gram661_run8Rows.map Grid.ofRows
private theorem box36653_13_gram661_run8_eq : (box36653_13_gram661_run0.bind (run row36653Orientation.signs 6 0x425154314321438054204286)) = box36653_13_gram661_run8 := by decide +kernel

private theorem box36653_13_gram661_run : box36653_13_gram660_left.bind (run row36653Orientation.signs 14 0x42515431432143805420428654636453658240815380318082508150) = box36653_13_gram661_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x42515431432143805420428654636453658240815380318082508150 box36653_13_gram661_run0_eq (box36653_13_gram661_run8_eq)

def box36653_13_gram661 : Tree 11 := .close 14 0x42515431432143805420428654636453658240815380318082508150
private theorem box36653_13_gram661_checked : box36653_13_gram661.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram660_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram661_run (by decide +kernel)

private def box36653_13_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram660_right.bind (run row36653Orientation.signs 8 0x4032405132415431423143214286438564536582543153804380318082508150))).map Grid.toRows)
private def box36653_13_gram662_run0 : Option (Grid 11) := box36653_13_gram662_run0Rows.map Grid.ofRows
private theorem box36653_13_gram662_run0_eq : (box36653_13_gram660_right.bind (run row36653Orientation.signs 8 0x4032405132415431423143214286438564536582543153804380318082508150)) = box36653_13_gram662_run0 := by decide +kernel

private def box36653_13_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram662_run0.bind (run row36653Orientation.signs 8 0x40324051324154314231432142864385))).map Grid.toRows)
private def box36653_13_gram662_run8 : Option (Grid 11) := box36653_13_gram662_run8Rows.map Grid.ofRows
private theorem box36653_13_gram662_run8_eq : (box36653_13_gram662_run0.bind (run row36653Orientation.signs 8 0x40324051324154314231432142864385)) = box36653_13_gram662_run8 := by decide +kernel

private theorem box36653_13_gram662_run : box36653_13_gram660_right.bind (run row36653Orientation.signs 16 0x4032405132415431423143214286438564536582543153804380318082508150) = box36653_13_gram662_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4032405132415431423143214286438564536582543153804380318082508150 box36653_13_gram662_run0_eq (box36653_13_gram662_run8_eq)

def box36653_13_gram662 : Tree 11 := .close 16 0x4032405132415431423143214286438564536582543153804380318082508150
private theorem box36653_13_gram662_checked : box36653_13_gram662.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram660_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram662_run (by decide +kernel)

def box36653_13_gram660 : Tree 11 := .split 0 0x0 0 8 (113591201807175) box36653_13_gram661 box36653_13_gram662
private theorem box36653_13_gram660_checked : box36653_13_gram660.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram659_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram660_run box36653_13_gram660_left_eq box36653_13_gram660_right_eq box36653_13_gram661_checked box36653_13_gram662_checked

private def box36653_13_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram659_right.bind (run row36653Orientation.signs 8 0x324143214380324042866453658240518241423154a842864385645365825380318082508150))).map Grid.toRows)
private def box36653_13_gram663_run0 : Option (Grid 11) := box36653_13_gram663_run0Rows.map Grid.ofRows
private theorem box36653_13_gram663_run0_eq : (box36653_13_gram659_right.bind (run row36653Orientation.signs 8 0x324143214380324042866453658240518241423154a842864385645365825380318082508150)) = box36653_13_gram663_run0 := by decide +kernel

private def box36653_13_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram663_run0.bind (run row36653Orientation.signs 8 0x324143214380324042866453658240518241423154a8))).map Grid.toRows)
private def box36653_13_gram663_run8 : Option (Grid 11) := box36653_13_gram663_run8Rows.map Grid.ofRows
private theorem box36653_13_gram663_run8_eq : (box36653_13_gram663_run0.bind (run row36653Orientation.signs 8 0x324143214380324042866453658240518241423154a8)) = box36653_13_gram663_run8 := by decide +kernel

private def box36653_13_gram663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram663_run8.bind (run row36653Orientation.signs 3 0x324143214380))).map Grid.toRows)
private def box36653_13_gram663_run16 : Option (Grid 11) := box36653_13_gram663_run16Rows.map Grid.ofRows
private theorem box36653_13_gram663_run16_eq : (box36653_13_gram663_run8.bind (run row36653Orientation.signs 3 0x324143214380)) = box36653_13_gram663_run16 := by decide +kernel

private theorem box36653_13_gram663_run : box36653_13_gram659_right.bind (run row36653Orientation.signs 19 0x324143214380324042866453658240518241423154a842864385645365825380318082508150) = box36653_13_gram663_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x324143214380324042866453658240518241423154a842864385645365825380318082508150 box36653_13_gram663_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x324143214380324042866453658240518241423154a8 box36653_13_gram663_run8_eq (box36653_13_gram663_run16_eq))

def box36653_13_gram663 : Tree 11 := .close 19 0x324143214380324042866453658240518241423154a842864385645365825380318082508150
private theorem box36653_13_gram663_checked : box36653_13_gram663.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram659_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram663_run (by decide +kernel)

def box36653_13_gram659 : Tree 11 := .split 7 0x4380531042514051318081502150 5 8 (-39324364909653) box36653_13_gram660 box36653_13_gram663
private theorem box36653_13_gram659_checked : box36653_13_gram659.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram655_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram659_run box36653_13_gram659_left_eq box36653_13_gram659_right_eq box36653_13_gram660_checked box36653_13_gram663_checked

def box36653_13_gram655 : Tree 11 := .split 0 0x0 0 5 (187858038704699) box36653_13_gram656 box36653_13_gram659
private theorem box36653_13_gram655_checked : box36653_13_gram655.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram654_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram655_run box36653_13_gram655_left_eq box36653_13_gram655_right_eq box36653_13_gram656_checked box36653_13_gram659_checked

private def box36653_13_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram654_right.bind (run row36653Orientation.signs 5 0x32603210608340833180))).map Grid.toRows)
private def box36653_13_gram664_run0 : Option (Grid 11) := box36653_13_gram664_run0Rows.map Grid.ofRows
private theorem box36653_13_gram664_run0_eq : (box36653_13_gram654_right.bind (run row36653Orientation.signs 5 0x32603210608340833180)) = box36653_13_gram664_run0 := by decide +kernel

private theorem box36653_13_gram664_run : box36653_13_gram654_right.bind (run row36653Orientation.signs 5 0x32603210608340833180) = box36653_13_gram664_run0 :=
  box36653_13_gram664_run0_eq

private def box36653_13_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram664_run0 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram664_left : Option (Grid 11) := box36653_13_gram664_leftRows.map Grid.ofRows
private theorem box36653_13_gram664_left_eq : splitChild? row36653Orientation.signs box36653_13_gram664_run0 0 0 0 5 (187858038704699) false = box36653_13_gram664_left := by decide +kernel

private def box36653_13_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram664_run0 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram664_right : Option (Grid 11) := box36653_13_gram664_rightRows.map Grid.ofRows
private theorem box36653_13_gram664_right_eq : splitChild? row36653Orientation.signs box36653_13_gram664_run0 0 0 0 5 (187858038704699) true = box36653_13_gram664_right := by decide +kernel

private def box36653_13_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram664_left.bind (run row36653Orientation.signs 8 0xa384618464834380612042104051815021505320))).map Grid.toRows)
private def box36653_13_gram665_run0 : Option (Grid 11) := box36653_13_gram665_run0Rows.map Grid.ofRows
private theorem box36653_13_gram665_run0_eq : (box36653_13_gram664_left.bind (run row36653Orientation.signs 8 0xa384618464834380612042104051815021505320)) = box36653_13_gram665_run0 := by decide +kernel

private def box36653_13_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram665_run0.bind (run row36653Orientation.signs 2 0xa3846184))).map Grid.toRows)
private def box36653_13_gram665_run8 : Option (Grid 11) := box36653_13_gram665_run8Rows.map Grid.ofRows
private theorem box36653_13_gram665_run8_eq : (box36653_13_gram665_run0.bind (run row36653Orientation.signs 2 0xa3846184)) = box36653_13_gram665_run8 := by decide +kernel

private theorem box36653_13_gram665_run : box36653_13_gram664_left.bind (run row36653Orientation.signs 10 0xa384618464834380612042104051815021505320) = box36653_13_gram665_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa384618464834380612042104051815021505320 box36653_13_gram665_run0_eq (box36653_13_gram665_run8_eq)

private def box36653_13_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram665_run8 0 0 0 8 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram665_left : Option (Grid 11) := box36653_13_gram665_leftRows.map Grid.ofRows
private theorem box36653_13_gram665_left_eq : splitChild? row36653Orientation.signs box36653_13_gram665_run8 0 0 0 8 (138346814106349) false = box36653_13_gram665_left := by decide +kernel

private def box36653_13_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram665_run8 0 0 0 8 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram665_right : Option (Grid 11) := box36653_13_gram665_rightRows.map Grid.ofRows
private theorem box36653_13_gram665_right_eq : splitChild? row36653Orientation.signs box36653_13_gram665_run8 0 0 0 8 (138346814106349) true = box36653_13_gram665_right := by decide +kernel

private def box36653_13_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram665_left.bind (run row36653Orientation.signs 8 0x81438142314242314321428664314380318082508150))).map Grid.toRows)
private def box36653_13_gram666_run0 : Option (Grid 11) := box36653_13_gram666_run0Rows.map Grid.ofRows
private theorem box36653_13_gram666_run0_eq : (box36653_13_gram665_left.bind (run row36653Orientation.signs 8 0x81438142314242314321428664314380318082508150)) = box36653_13_gram666_run0 := by decide +kernel

private def box36653_13_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram666_run0.bind (run row36653Orientation.signs 3 0x814381423142))).map Grid.toRows)
private def box36653_13_gram666_run8 : Option (Grid 11) := box36653_13_gram666_run8Rows.map Grid.ofRows
private theorem box36653_13_gram666_run8_eq : (box36653_13_gram666_run0.bind (run row36653Orientation.signs 3 0x814381423142)) = box36653_13_gram666_run8 := by decide +kernel

private theorem box36653_13_gram666_run : box36653_13_gram665_left.bind (run row36653Orientation.signs 11 0x81438142314242314321428664314380318082508150) = box36653_13_gram666_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x81438142314242314321428664314380318082508150 box36653_13_gram666_run0_eq (box36653_13_gram666_run8_eq)

def box36653_13_gram666 : Tree 11 := .close 11 0x81438142314242314321428664314380318082508150
private theorem box36653_13_gram666_checked : box36653_13_gram666.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram665_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram666_run (by decide +kernel)

private def box36653_13_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram665_right.bind (run row36653Orientation.signs 8 0x6140612040866485406360524051652065846052653164315431438053a86184a3544083658240516431543153804380318082508150))).map Grid.toRows)
private def box36653_13_gram667_run0 : Option (Grid 11) := box36653_13_gram667_run0Rows.map Grid.ofRows
private theorem box36653_13_gram667_run0_eq : (box36653_13_gram665_right.bind (run row36653Orientation.signs 8 0x6140612040866485406360524051652065846052653164315431438053a86184a3544083658240516431543153804380318082508150)) = box36653_13_gram667_run0 := by decide +kernel

private def box36653_13_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram667_run0.bind (run row36653Orientation.signs 8 0x6140612040866485406360524051652065846052653164315431438053a86184a35440836582))).map Grid.toRows)
private def box36653_13_gram667_run8 : Option (Grid 11) := box36653_13_gram667_run8Rows.map Grid.ofRows
private theorem box36653_13_gram667_run8_eq : (box36653_13_gram667_run0.bind (run row36653Orientation.signs 8 0x6140612040866485406360524051652065846052653164315431438053a86184a35440836582)) = box36653_13_gram667_run8 := by decide +kernel

private def box36653_13_gram667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram667_run8.bind (run row36653Orientation.signs 8 0x61406120408664854063605240516520658460526531))).map Grid.toRows)
private def box36653_13_gram667_run16 : Option (Grid 11) := box36653_13_gram667_run16Rows.map Grid.ofRows
private theorem box36653_13_gram667_run16_eq : (box36653_13_gram667_run8.bind (run row36653Orientation.signs 8 0x61406120408664854063605240516520658460526531)) = box36653_13_gram667_run16 := by decide +kernel

private def box36653_13_gram667_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram667_run16.bind (run row36653Orientation.signs 3 0x614061204086))).map Grid.toRows)
private def box36653_13_gram667_run24 : Option (Grid 11) := box36653_13_gram667_run24Rows.map Grid.ofRows
private theorem box36653_13_gram667_run24_eq : (box36653_13_gram667_run16.bind (run row36653Orientation.signs 3 0x614061204086)) = box36653_13_gram667_run24 := by decide +kernel

private theorem box36653_13_gram667_run : box36653_13_gram665_right.bind (run row36653Orientation.signs 27 0x6140612040866485406360524051652065846052653164315431438053a86184a3544083658240516431543153804380318082508150) = box36653_13_gram667_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x6140612040866485406360524051652065846052653164315431438053a86184a3544083658240516431543153804380318082508150 box36653_13_gram667_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x6140612040866485406360524051652065846052653164315431438053a86184a35440836582 box36653_13_gram667_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x61406120408664854063605240516520658460526531 box36653_13_gram667_run16_eq (box36653_13_gram667_run24_eq)))

def box36653_13_gram667 : Tree 11 := .close 27 0x6140612040866485406360524051652065846052653164315431438053a86184a3544083658240516431543153804380318082508150
private theorem box36653_13_gram667_checked : box36653_13_gram667.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram665_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram667_run (by decide +kernel)

def box36653_13_gram665 : Tree 11 := .split 10 0xa384618464834380612042104051815021505320 0 8 (138346814106349) box36653_13_gram666 box36653_13_gram667
private theorem box36653_13_gram665_checked : box36653_13_gram665.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram664_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram665_run box36653_13_gram665_left_eq box36653_13_gram665_right_eq box36653_13_gram666_checked box36653_13_gram667_checked

private def box36653_13_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram664_right.bind (run row36653Orientation.signs 8 0x405154104051541040515320312054103210405121506520))).map Grid.toRows)
private def box36653_13_gram668_run0 : Option (Grid 11) := box36653_13_gram668_run0Rows.map Grid.ofRows
private theorem box36653_13_gram668_run0_eq : (box36653_13_gram664_right.bind (run row36653Orientation.signs 8 0x405154104051541040515320312054103210405121506520)) = box36653_13_gram668_run0 := by decide +kernel

private def box36653_13_gram668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram668_run0.bind (run row36653Orientation.signs 4 0x4051541040515410))).map Grid.toRows)
private def box36653_13_gram668_run8 : Option (Grid 11) := box36653_13_gram668_run8Rows.map Grid.ofRows
private theorem box36653_13_gram668_run8_eq : (box36653_13_gram668_run0.bind (run row36653Orientation.signs 4 0x4051541040515410)) = box36653_13_gram668_run8 := by decide +kernel

private theorem box36653_13_gram668_run : box36653_13_gram664_right.bind (run row36653Orientation.signs 12 0x405154104051541040515320312054103210405121506520) = box36653_13_gram668_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x405154104051541040515320312054103210405121506520 box36653_13_gram668_run0_eq (box36653_13_gram668_run8_eq)

private def box36653_13_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram668_run8 0 0 0 8 (138346814106349) false).map Grid.toRows)
private def box36653_13_gram668_left : Option (Grid 11) := box36653_13_gram668_leftRows.map Grid.ofRows
private theorem box36653_13_gram668_left_eq : splitChild? row36653Orientation.signs box36653_13_gram668_run8 0 0 0 8 (138346814106349) false = box36653_13_gram668_left := by decide +kernel

private def box36653_13_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram668_run8 0 0 0 8 (138346814106349) true).map Grid.toRows)
private def box36653_13_gram668_right : Option (Grid 11) := box36653_13_gram668_rightRows.map Grid.ofRows
private theorem box36653_13_gram668_right_eq : splitChild? row36653Orientation.signs box36653_13_gram668_run8 0 0 0 8 (138346814106349) true = box36653_13_gram668_right := by decide +kernel

private def box36653_13_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram668_left.bind (run row36653Orientation.signs 8 0x108481644063605264314380316065206120651061844063605264316520612065846052643154314380612061846453654365824051543153804380318082508150))).map Grid.toRows)
private def box36653_13_gram669_run0 : Option (Grid 11) := box36653_13_gram669_run0Rows.map Grid.ofRows
private theorem box36653_13_gram669_run0_eq : (box36653_13_gram668_left.bind (run row36653Orientation.signs 8 0x108481644063605264314380316065206120651061844063605264316520612065846052643154314380612061846453654365824051543153804380318082508150)) = box36653_13_gram669_run0 := by decide +kernel

private def box36653_13_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram669_run0.bind (run row36653Orientation.signs 8 0x1084816440636052643143803160652061206510618440636052643165206120658460526431543143806120618464536543))).map Grid.toRows)
private def box36653_13_gram669_run8 : Option (Grid 11) := box36653_13_gram669_run8Rows.map Grid.ofRows
private theorem box36653_13_gram669_run8_eq : (box36653_13_gram669_run0.bind (run row36653Orientation.signs 8 0x1084816440636052643143803160652061206510618440636052643165206120658460526431543143806120618464536543)) = box36653_13_gram669_run8 := by decide +kernel

private def box36653_13_gram669_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram669_run8.bind (run row36653Orientation.signs 8 0x10848164406360526431438031606520612065106184406360526431652061206584))).map Grid.toRows)
private def box36653_13_gram669_run16 : Option (Grid 11) := box36653_13_gram669_run16Rows.map Grid.ofRows
private theorem box36653_13_gram669_run16_eq : (box36653_13_gram669_run8.bind (run row36653Orientation.signs 8 0x10848164406360526431438031606520612065106184406360526431652061206584)) = box36653_13_gram669_run16 := by decide +kernel

private def box36653_13_gram669_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram669_run16.bind (run row36653Orientation.signs 8 0x108481644063605264314380316065206120))).map Grid.toRows)
private def box36653_13_gram669_run24 : Option (Grid 11) := box36653_13_gram669_run24Rows.map Grid.ofRows
private theorem box36653_13_gram669_run24_eq : (box36653_13_gram669_run16.bind (run row36653Orientation.signs 8 0x108481644063605264314380316065206120)) = box36653_13_gram669_run24 := by decide +kernel

private def box36653_13_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram669_run24.bind (run row36653Orientation.signs 1 0x1084))).map Grid.toRows)
private def box36653_13_gram669_run32 : Option (Grid 11) := box36653_13_gram669_run32Rows.map Grid.ofRows
private theorem box36653_13_gram669_run32_eq : (box36653_13_gram669_run24.bind (run row36653Orientation.signs 1 0x1084)) = box36653_13_gram669_run32 := by decide +kernel

private theorem box36653_13_gram669_run : box36653_13_gram668_left.bind (run row36653Orientation.signs 33 0x108481644063605264314380316065206120651061844063605264316520612065846052643154314380612061846453654365824051543153804380318082508150) = box36653_13_gram669_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x108481644063605264314380316065206120651061844063605264316520612065846052643154314380612061846453654365824051543153804380318082508150 box36653_13_gram669_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x1084816440636052643143803160652061206510618440636052643165206120658460526431543143806120618464536543 box36653_13_gram669_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x10848164406360526431438031606520612065106184406360526431652061206584 box36653_13_gram669_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x108481644063605264314380316065206120 box36653_13_gram669_run24_eq (box36653_13_gram669_run32_eq))))

def box36653_13_gram669 : Tree 11 := .close 33 0x108481644063605264314380316065206120651061844063605264316520612065846052643154314380612061846453654365824051543153804380318082508150
private theorem box36653_13_gram669_checked : box36653_13_gram669.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram668_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram669_run (by decide +kernel)

private def box36653_13_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram668_right.bind (run row36653Orientation.signs 8 0x5460652054104086648565844063605240516431543143806520612053a86584a3544083645365826052405154316580538043803180825081508130))).map Grid.toRows)
private def box36653_13_gram670_run0 : Option (Grid 11) := box36653_13_gram670_run0Rows.map Grid.ofRows
private theorem box36653_13_gram670_run0_eq : (box36653_13_gram668_right.bind (run row36653Orientation.signs 8 0x5460652054104086648565844063605240516431543143806520612053a86584a3544083645365826052405154316580538043803180825081508130)) = box36653_13_gram670_run0 := by decide +kernel

private def box36653_13_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram670_run0.bind (run row36653Orientation.signs 8 0x5460652054104086648565844063605240516431543143806520612053a86584a35440836453658260524051))).map Grid.toRows)
private def box36653_13_gram670_run8 : Option (Grid 11) := box36653_13_gram670_run8Rows.map Grid.ofRows
private theorem box36653_13_gram670_run8_eq : (box36653_13_gram670_run0.bind (run row36653Orientation.signs 8 0x5460652054104086648565844063605240516431543143806520612053a86584a35440836453658260524051)) = box36653_13_gram670_run8 := by decide +kernel

private def box36653_13_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram670_run8.bind (run row36653Orientation.signs 8 0x54606520541040866485658440636052405164315431438065206120))).map Grid.toRows)
private def box36653_13_gram670_run16 : Option (Grid 11) := box36653_13_gram670_run16Rows.map Grid.ofRows
private theorem box36653_13_gram670_run16_eq : (box36653_13_gram670_run8.bind (run row36653Orientation.signs 8 0x54606520541040866485658440636052405164315431438065206120)) = box36653_13_gram670_run16 := by decide +kernel

private def box36653_13_gram670_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram670_run16.bind (run row36653Orientation.signs 6 0x546065205410408664856584))).map Grid.toRows)
private def box36653_13_gram670_run24 : Option (Grid 11) := box36653_13_gram670_run24Rows.map Grid.ofRows
private theorem box36653_13_gram670_run24_eq : (box36653_13_gram670_run16.bind (run row36653Orientation.signs 6 0x546065205410408664856584)) = box36653_13_gram670_run24 := by decide +kernel

private theorem box36653_13_gram670_run : box36653_13_gram668_right.bind (run row36653Orientation.signs 30 0x5460652054104086648565844063605240516431543143806520612053a86584a3544083645365826052405154316580538043803180825081508130) = box36653_13_gram670_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x5460652054104086648565844063605240516431543143806520612053a86584a3544083645365826052405154316580538043803180825081508130 box36653_13_gram670_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x5460652054104086648565844063605240516431543143806520612053a86584a35440836453658260524051 box36653_13_gram670_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x54606520541040866485658440636052405164315431438065206120 box36653_13_gram670_run16_eq (box36653_13_gram670_run24_eq)))

def box36653_13_gram670 : Tree 11 := .close 30 0x5460652054104086648565844063605240516431543143806520612053a86584a3544083645365826052405154316580538043803180825081508130
private theorem box36653_13_gram670_checked : box36653_13_gram670.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram668_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram670_run (by decide +kernel)

def box36653_13_gram668 : Tree 11 := .split 12 0x405154104051541040515320312054103210405121506520 0 8 (138346814106349) box36653_13_gram669 box36653_13_gram670
private theorem box36653_13_gram668_checked : box36653_13_gram668.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram664_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram668_run box36653_13_gram668_left_eq box36653_13_gram668_right_eq box36653_13_gram669_checked box36653_13_gram670_checked

def box36653_13_gram664 : Tree 11 := .split 5 0x32603210608340833180 0 5 (187858038704699) box36653_13_gram665 box36653_13_gram668
private theorem box36653_13_gram664_checked : box36653_13_gram664.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram654_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram664_run box36653_13_gram664_left_eq box36653_13_gram664_right_eq box36653_13_gram665_checked box36653_13_gram668_checked

def box36653_13_gram654 : Tree 11 := .split 0 0x0 0 8 (125969007956762) box36653_13_gram655 box36653_13_gram664
private theorem box36653_13_gram654_checked : box36653_13_gram654.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram653_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram654_run box36653_13_gram654_left_eq box36653_13_gram654_right_eq box36653_13_gram655_checked box36653_13_gram664_checked

private def box36653_13_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram653_right.bind (run row36653Orientation.signs 8 0x53403140531061846483604343808140405154a8))).map Grid.toRows)
private def box36653_13_gram671_run0 : Option (Grid 11) := box36653_13_gram671_run0Rows.map Grid.ofRows
private theorem box36653_13_gram671_run0_eq : (box36653_13_gram653_right.bind (run row36653Orientation.signs 8 0x53403140531061846483604343808140405154a8)) = box36653_13_gram671_run0 := by decide +kernel

private def box36653_13_gram671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram671_run0.bind (run row36653Orientation.signs 2 0x53403140))).map Grid.toRows)
private def box36653_13_gram671_run8 : Option (Grid 11) := box36653_13_gram671_run8Rows.map Grid.ofRows
private theorem box36653_13_gram671_run8_eq : (box36653_13_gram671_run0.bind (run row36653Orientation.signs 2 0x53403140)) = box36653_13_gram671_run8 := by decide +kernel

private theorem box36653_13_gram671_run : box36653_13_gram653_right.bind (run row36653Orientation.signs 10 0x53403140531061846483604343808140405154a8) = box36653_13_gram671_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53403140531061846483604343808140405154a8 box36653_13_gram671_run0_eq (box36653_13_gram671_run8_eq)

private def box36653_13_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram671_run8 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram671_left : Option (Grid 11) := box36653_13_gram671_leftRows.map Grid.ofRows
private theorem box36653_13_gram671_left_eq : splitChild? row36653Orientation.signs box36653_13_gram671_run8 0 0 0 8 (125969007956762) false = box36653_13_gram671_left := by decide +kernel

private def box36653_13_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram671_run8 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram671_right : Option (Grid 11) := box36653_13_gram671_rightRows.map Grid.ofRows
private theorem box36653_13_gram671_right_eq : splitChild? row36653Orientation.signs box36653_13_gram671_run8 0 0 0 8 (125969007956762) true = box36653_13_gram671_right := by decide +kernel

private def box36653_13_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram671_left.bind (run row36653Orientation.signs 8 0x40866485406360526520645365436043538043806520))).map Grid.toRows)
private def box36653_13_gram672_run0 : Option (Grid 11) := box36653_13_gram672_run0Rows.map Grid.ofRows
private theorem box36653_13_gram672_run0_eq : (box36653_13_gram671_left.bind (run row36653Orientation.signs 8 0x40866485406360526520645365436043538043806520)) = box36653_13_gram672_run0 := by decide +kernel

private def box36653_13_gram672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram672_run0.bind (run row36653Orientation.signs 3 0x408664854063))).map Grid.toRows)
private def box36653_13_gram672_run8 : Option (Grid 11) := box36653_13_gram672_run8Rows.map Grid.ofRows
private theorem box36653_13_gram672_run8_eq : (box36653_13_gram672_run0.bind (run row36653Orientation.signs 3 0x408664854063)) = box36653_13_gram672_run8 := by decide +kernel

private theorem box36653_13_gram672_run : box36653_13_gram671_left.bind (run row36653Orientation.signs 11 0x40866485406360526520645365436043538043806520) = box36653_13_gram672_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40866485406360526520645365436043538043806520 box36653_13_gram672_run0_eq (box36653_13_gram672_run8_eq)

def box36653_13_gram672 : Tree 11 := .close 11 0x40866485406360526520645365436043538043806520
private theorem box36653_13_gram672_checked : box36653_13_gram672.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram671_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram672_run (by decide +kernel)

private def box36653_13_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram671_right.bind (run row36653Orientation.signs 8 0x603232616051504163213260615031406520548665846083408364536143604340515341643154314380318065206120))).map Grid.toRows)
private def box36653_13_gram673_run0 : Option (Grid 11) := box36653_13_gram673_run0Rows.map Grid.ofRows
private theorem box36653_13_gram673_run0_eq : (box36653_13_gram671_right.bind (run row36653Orientation.signs 8 0x603232616051504163213260615031406520548665846083408364536143604340515341643154314380318065206120)) = box36653_13_gram673_run0 := by decide +kernel

private def box36653_13_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram673_run0.bind (run row36653Orientation.signs 8 0x6032326160515041632132606150314065205486658460834083645361436043))).map Grid.toRows)
private def box36653_13_gram673_run8 : Option (Grid 11) := box36653_13_gram673_run8Rows.map Grid.ofRows
private theorem box36653_13_gram673_run8_eq : (box36653_13_gram673_run0.bind (run row36653Orientation.signs 8 0x6032326160515041632132606150314065205486658460834083645361436043)) = box36653_13_gram673_run8 := by decide +kernel

private def box36653_13_gram673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram673_run8.bind (run row36653Orientation.signs 8 0x60323261605150416321326061503140))).map Grid.toRows)
private def box36653_13_gram673_run16 : Option (Grid 11) := box36653_13_gram673_run16Rows.map Grid.ofRows
private theorem box36653_13_gram673_run16_eq : (box36653_13_gram673_run8.bind (run row36653Orientation.signs 8 0x60323261605150416321326061503140)) = box36653_13_gram673_run16 := by decide +kernel

private theorem box36653_13_gram673_run : box36653_13_gram671_right.bind (run row36653Orientation.signs 24 0x603232616051504163213260615031406520548665846083408364536143604340515341643154314380318065206120) = box36653_13_gram673_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x603232616051504163213260615031406520548665846083408364536143604340515341643154314380318065206120 box36653_13_gram673_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x6032326160515041632132606150314065205486658460834083645361436043 box36653_13_gram673_run8_eq (box36653_13_gram673_run16_eq))

def box36653_13_gram673 : Tree 11 := .close 24 0x603232616051504163213260615031406520548665846083408364536143604340515341643154314380318065206120
private theorem box36653_13_gram673_checked : box36653_13_gram673.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram671_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram673_run (by decide +kernel)

def box36653_13_gram671 : Tree 11 := .split 10 0x53403140531061846483604343808140405154a8 0 8 (125969007956762) box36653_13_gram672 box36653_13_gram673
private theorem box36653_13_gram671_checked : box36653_13_gram671.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram653_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram671_run box36653_13_gram671_left_eq box36653_13_gram671_right_eq box36653_13_gram672_checked box36653_13_gram673_checked

def box36653_13_gram653 : Tree 11 := .split 1 0x2150 5 8 (-26946558760065) box36653_13_gram654 box36653_13_gram671
private theorem box36653_13_gram653_checked : box36653_13_gram653.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram637_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram653_run box36653_13_gram653_left_eq box36653_13_gram653_right_eq box36653_13_gram654_checked box36653_13_gram671_checked

def box36653_13_gram637 : Tree 11 := .split 0 0x0 0 5 (175480232555112) box36653_13_gram638 box36653_13_gram653
theorem box36653_13_gram637_checked : box36653_13_gram637.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram583_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram637_run box36653_13_gram637_left_eq box36653_13_gram637_right_eq box36653_13_gram638_checked box36653_13_gram653_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram100_right.bind (run row30328Orientation.signs 6 0x71a5327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram134_run0 : Option (Grid 12) := box30328_30_gram134_run0Rows.map Grid.ofRows
private theorem box30328_30_gram134_run0_eq : (box30328_30_gram100_right.bind (run row30328Orientation.signs 6 0x71a5327072b5a1b5b2a5ba75)) = box30328_30_gram134_run0 := by decide +kernel

private theorem box30328_30_gram134_run : box30328_30_gram100_right.bind (run row30328Orientation.signs 6 0x71a5327072b5a1b5b2a5ba75) = box30328_30_gram134_run0 :=
  box30328_30_gram134_run0_eq

private def box30328_30_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram134_run0 0 0 0 5 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram134_left : Option (Grid 12) := box30328_30_gram134_leftRows.map Grid.ofRows
private theorem box30328_30_gram134_left_eq : splitChild? row30328Orientation.signs box30328_30_gram134_run0 0 0 0 5 (108467895340888) false = box30328_30_gram134_left := by decide +kernel

private def box30328_30_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram134_run0 0 0 0 5 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram134_right : Option (Grid 12) := box30328_30_gram134_rightRows.map Grid.ofRows
private theorem box30328_30_gram134_right_eq : splitChild? row30328Orientation.signs box30328_30_gram134_run0 0 0 0 5 (108467895340888) true = box30328_30_gram134_right := by decide +kernel

private def box30328_30_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram134_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_30_gram135_run0 : Option (Grid 12) := box30328_30_gram135_run0Rows.map Grid.ofRows
private theorem box30328_30_gram135_run0_eq : (box30328_30_gram134_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_30_gram135_run0 := by decide +kernel

private theorem box30328_30_gram135_run : box30328_30_gram134_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_30_gram135_run0 :=
  box30328_30_gram135_run0_eq

private def box30328_30_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram135_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram135_left : Option (Grid 12) := box30328_30_gram135_leftRows.map Grid.ofRows
private theorem box30328_30_gram135_left_eq : splitChild? row30328Orientation.signs box30328_30_gram135_run0 0 0 0 7 (108467895340888) false = box30328_30_gram135_left := by decide +kernel

private def box30328_30_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram135_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram135_right : Option (Grid 12) := box30328_30_gram135_rightRows.map Grid.ofRows
private theorem box30328_30_gram135_right_eq : splitChild? row30328Orientation.signs box30328_30_gram135_run0 0 0 0 7 (108467895340888) true = box30328_30_gram135_right := by decide +kernel

private def box30328_30_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram135_left.bind (run row30328Orientation.signs 32 0x875287327286827687538653825372536372635265b0537082305320321053b7b07380736072b3a0317031b7b073a372a072b3a032703120721071a5b073b3a2a372a072b052b271a0513270a1207120721071a5a172a07271207210))).map Grid.toRows)
private def box30328_30_gram136_run0 : Option (Grid 12) := box30328_30_gram136_run0Rows.map Grid.ofRows
private theorem box30328_30_gram136_run0_eq : (box30328_30_gram135_left.bind (run row30328Orientation.signs 32 0x875287327286827687538653825372536372635265b0537082305320321053b7b07380736072b3a0317031b7b073a372a072b3a032703120721071a5b073b3a2a372a072b052b271a0513270a1207120721071a5a172a07271207210)) = box30328_30_gram136_run0 := by decide +kernel

private def box30328_30_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram136_run0.bind (run row30328Orientation.signs 14 0x875287327286827687538653825372536372635265b0537082305320))).map Grid.toRows)
private def box30328_30_gram136_run32 : Option (Grid 12) := box30328_30_gram136_run32Rows.map Grid.ofRows
private theorem box30328_30_gram136_run32_eq : (box30328_30_gram136_run0.bind (run row30328Orientation.signs 14 0x875287327286827687538653825372536372635265b0537082305320)) = box30328_30_gram136_run32 := by decide +kernel

private theorem box30328_30_gram136_run : box30328_30_gram135_left.bind (run row30328Orientation.signs 46 0x875287327286827687538653825372536372635265b0537082305320321053b7b07380736072b3a0317031b7b073a372a072b3a032703120721071a5b073b3a2a372a072b052b271a0513270a1207120721071a5a172a07271207210) = box30328_30_gram136_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x875287327286827687538653825372536372635265b0537082305320321053b7b07380736072b3a0317031b7b073a372a072b3a032703120721071a5b073b3a2a372a072b052b271a0513270a1207120721071a5a172a07271207210 box30328_30_gram136_run0_eq (box30328_30_gram136_run32_eq)

def box30328_30_gram136 : Tree 12 := .close 46 0x875287327286827687538653825372536372635265b0537082305320321053b7b07380736072b3a0317031b7b073a372a072b3a032703120721071a5b073b3a2a372a072b052b271a0513270a1207120721071a5a172a07271207210
private theorem box30328_30_gram136_checked : box30328_30_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram135_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram136_run (by decide +kernel)

private def box30328_30_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram135_right.bind (run row30328Orientation.signs 32 0x876287327286827672638653825363728732763265325320321063b882b6865365b08650b2503150632053203120321053b731b7b0738073605265b0b3a06370b073a3726072b052b3a0b210321031b7b073a072b052b3a03120b210b0736572a372b3a032707120721071a5b073a372a072a05172a0a1207120b3a7a3726372a072327072507230))).map Grid.toRows)
private def box30328_30_gram137_run0 : Option (Grid 12) := box30328_30_gram137_run0Rows.map Grid.ofRows
private theorem box30328_30_gram137_run0_eq : (box30328_30_gram135_right.bind (run row30328Orientation.signs 32 0x876287327286827672638653825363728732763265325320321063b882b6865365b08650b2503150632053203120321053b731b7b0738073605265b0b3a06370b073a3726072b052b3a0b210321031b7b073a072b052b3a03120b210b0736572a372b3a032707120721071a5b073a372a072a05172a0a1207120b3a7a3726372a072327072507230)) = box30328_30_gram137_run0 := by decide +kernel

private def box30328_30_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram137_run0.bind (run row30328Orientation.signs 32 0x876287327286827672638653825363728732763265325320321063b882b6865365b08650b2503150632053203120321053b731b7b0738073605265b0b3a06370b073a3726072b052))).map Grid.toRows)
private def box30328_30_gram137_run32 : Option (Grid 12) := box30328_30_gram137_run32Rows.map Grid.ofRows
private theorem box30328_30_gram137_run32_eq : (box30328_30_gram137_run0.bind (run row30328Orientation.signs 32 0x876287327286827672638653825363728732763265325320321063b882b6865365b08650b2503150632053203120321053b731b7b0738073605265b0b3a06370b073a3726072b052)) = box30328_30_gram137_run32 := by decide +kernel

private def box30328_30_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram137_run32.bind (run row30328Orientation.signs 4 0x8762873272868276))).map Grid.toRows)
private def box30328_30_gram137_run64 : Option (Grid 12) := box30328_30_gram137_run64Rows.map Grid.ofRows
private theorem box30328_30_gram137_run64_eq : (box30328_30_gram137_run32.bind (run row30328Orientation.signs 4 0x8762873272868276)) = box30328_30_gram137_run64 := by decide +kernel

private theorem box30328_30_gram137_run : box30328_30_gram135_right.bind (run row30328Orientation.signs 68 0x876287327286827672638653825363728732763265325320321063b882b6865365b08650b2503150632053203120321053b731b7b0738073605265b0b3a06370b073a3726072b052b3a0b210321031b7b073a072b052b3a03120b210b0736572a372b3a032707120721071a5b073a372a072a05172a0a1207120b3a7a3726372a072327072507230) = box30328_30_gram137_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x876287327286827672638653825363728732763265325320321063b882b6865365b08650b2503150632053203120321053b731b7b0738073605265b0b3a06370b073a3726072b052b3a0b210321031b7b073a072b052b3a03120b210b0736572a372b3a032707120721071a5b073a372a072a05172a0a1207120b3a7a3726372a072327072507230 box30328_30_gram137_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x876287327286827672638653825363728732763265325320321063b882b6865365b08650b2503150632053203120321053b731b7b0738073605265b0b3a06370b073a3726072b052 box30328_30_gram137_run32_eq (box30328_30_gram137_run64_eq))

def box30328_30_gram137 : Tree 12 := .close 68 0x876287327286827672638653825363728732763265325320321063b882b6865365b08650b2503150632053203120321053b731b7b0738073605265b0b3a06370b073a3726072b052b3a0b210321031b7b073a072b052b3a03120b210b0736572a372b3a032707120721071a5b073a372a072a05172a0a1207120b3a7a3726372a072327072507230
private theorem box30328_30_gram137_checked : box30328_30_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram135_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram137_run (by decide +kernel)

def box30328_30_gram135 : Tree 12 := .split 3 0xb052a0512150 0 7 (108467895340888) box30328_30_gram136 box30328_30_gram137
private theorem box30328_30_gram135_checked : box30328_30_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram134_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram135_run box30328_30_gram135_left_eq box30328_30_gram135_right_eq box30328_30_gram136_checked box30328_30_gram137_checked

private def box30328_30_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram134_right.bind (run row30328Orientation.signs 5 0x3120b0524251a0512150))).map Grid.toRows)
private def box30328_30_gram138_run0 : Option (Grid 12) := box30328_30_gram138_run0Rows.map Grid.ofRows
private theorem box30328_30_gram138_run0_eq : (box30328_30_gram134_right.bind (run row30328Orientation.signs 5 0x3120b0524251a0512150)) = box30328_30_gram138_run0 := by decide +kernel

private theorem box30328_30_gram138_run : box30328_30_gram134_right.bind (run row30328Orientation.signs 5 0x3120b0524251a0512150) = box30328_30_gram138_run0 :=
  box30328_30_gram138_run0_eq

private def box30328_30_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram138_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram138_left : Option (Grid 12) := box30328_30_gram138_leftRows.map Grid.ofRows
private theorem box30328_30_gram138_left_eq : splitChild? row30328Orientation.signs box30328_30_gram138_run0 0 0 0 7 (108467895340888) false = box30328_30_gram138_left := by decide +kernel

private def box30328_30_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram138_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram138_right : Option (Grid 12) := box30328_30_gram138_rightRows.map Grid.ofRows
private theorem box30328_30_gram138_right_eq : splitChild? row30328Orientation.signs box30328_30_gram138_run0 0 0 0 7 (108467895340888) true = box30328_30_gram138_right := by decide +kernel

private def box30328_30_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram138_left.bind (run row30328Orientation.signs 31 0xb370b073b3a0a372321031b7b073b3a0a372321031b7b073b3a0b073a372a072b052b271a05132707210b3a771a5a372a172721071a5a172327071207210))).map Grid.toRows)
private def box30328_30_gram139_run0 : Option (Grid 12) := box30328_30_gram139_run0Rows.map Grid.ofRows
private theorem box30328_30_gram139_run0_eq : (box30328_30_gram138_left.bind (run row30328Orientation.signs 31 0xb370b073b3a0a372321031b7b073b3a0a372321031b7b073b3a0b073a372a072b052b271a05132707210b3a771a5a372a172721071a5a172327071207210)) = box30328_30_gram139_run0 := by decide +kernel

private theorem box30328_30_gram139_run : box30328_30_gram138_left.bind (run row30328Orientation.signs 31 0xb370b073b3a0a372321031b7b073b3a0a372321031b7b073b3a0b073a372a072b052b271a05132707210b3a771a5a372a172721071a5a172327071207210) = box30328_30_gram139_run0 :=
  box30328_30_gram139_run0_eq

private def box30328_30_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram139_run0 0 0 5 7 (-179766600094222) false).map Grid.toRows)
private def box30328_30_gram139_left : Option (Grid 12) := box30328_30_gram139_leftRows.map Grid.ofRows
private theorem box30328_30_gram139_left_eq : splitChild? row30328Orientation.signs box30328_30_gram139_run0 0 0 5 7 (-179766600094222) false = box30328_30_gram139_left := by decide +kernel

private def box30328_30_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram139_run0 0 0 5 7 (-179766600094222) true).map Grid.toRows)
private def box30328_30_gram139_right : Option (Grid 12) := box30328_30_gram139_rightRows.map Grid.ofRows
private theorem box30328_30_gram139_right_eq : splitChild? row30328Orientation.signs box30328_30_gram139_run0 0 0 5 7 (-179766600094222) true = box30328_30_gram139_right := by decide +kernel

private def box30328_30_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram139_left.bind (run row30328Orientation.signs 32 0x72a5a28442a342837263a853a25343a2a48253824382a372a8324271748063b8728682767483a2538672a3728052873282b68073a853865365a28762653274b1403163b843b882b686738753a2538253a37263728230713053203210807387533170721053b731b7a8b572b571a5))).map Grid.toRows)
private def box30328_30_gram140_run0 : Option (Grid 12) := box30328_30_gram140_run0Rows.map Grid.ofRows
private theorem box30328_30_gram140_run0_eq : (box30328_30_gram139_left.bind (run row30328Orientation.signs 32 0x72a5a28442a342837263a853a25343a2a48253824382a372a8324271748063b8728682767483a2538672a3728052873282b68073a853865365a28762653274b1403163b843b882b686738753a2538253a37263728230713053203210807387533170721053b731b7a8b572b571a5)) = box30328_30_gram140_run0 := by decide +kernel

private def box30328_30_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram140_run0.bind (run row30328Orientation.signs 23 0x72a5a28442a342837263a853a25343a2a48253824382a372a8324271748063b8728682767483a2538672a3728052))).map Grid.toRows)
private def box30328_30_gram140_run32 : Option (Grid 12) := box30328_30_gram140_run32Rows.map Grid.ofRows
private theorem box30328_30_gram140_run32_eq : (box30328_30_gram140_run0.bind (run row30328Orientation.signs 23 0x72a5a28442a342837263a853a25343a2a48253824382a372a8324271748063b8728682767483a2538672a3728052)) = box30328_30_gram140_run32 := by decide +kernel

private theorem box30328_30_gram140_run : box30328_30_gram139_left.bind (run row30328Orientation.signs 55 0x72a5a28442a342837263a853a25343a2a48253824382a372a8324271748063b8728682767483a2538672a3728052873282b68073a853865365a28762653274b1403163b843b882b686738753a2538253a37263728230713053203210807387533170721053b731b7a8b572b571a5) = box30328_30_gram140_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x72a5a28442a342837263a853a25343a2a48253824382a372a8324271748063b8728682767483a2538672a3728052873282b68073a853865365a28762653274b1403163b843b882b686738753a2538253a37263728230713053203210807387533170721053b731b7a8b572b571a5 box30328_30_gram140_run0_eq (box30328_30_gram140_run32_eq)

def box30328_30_gram140 : Tree 12 := .close 55 0x72a5a28442a342837263a853a25343a2a48253824382a372a8324271748063b8728682767483a2538672a3728052873282b68073a853865365a28762653274b1403163b843b882b686738753a2538253a37263728230713053203210807387533170721053b731b7a8b572b571a5
private theorem box30328_30_gram140_checked : box30328_30_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram139_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram140_run (by decide +kernel)

private def box30328_30_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram139_right.bind (run row30328Orientation.signs 32 0x70b5b075b06565838653705365726372653276b1b07153705320321063b8b1a5a175867387536372617260723170532071207210321053b731b765a772b5b1a571a5ba75a175))).map Grid.toRows)
private def box30328_30_gram141_run0 : Option (Grid 12) := box30328_30_gram141_run0Rows.map Grid.ofRows
private theorem box30328_30_gram141_run0_eq : (box30328_30_gram139_right.bind (run row30328Orientation.signs 32 0x70b5b075b06565838653705365726372653276b1b07153705320321063b8b1a5a175867387536372617260723170532071207210321053b731b765a772b5b1a571a5ba75a175)) = box30328_30_gram141_run0 := by decide +kernel

private def box30328_30_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram141_run0.bind (run row30328Orientation.signs 3 0x70b5b075b065))).map Grid.toRows)
private def box30328_30_gram141_run32 : Option (Grid 12) := box30328_30_gram141_run32Rows.map Grid.ofRows
private theorem box30328_30_gram141_run32_eq : (box30328_30_gram141_run0.bind (run row30328Orientation.signs 3 0x70b5b075b065)) = box30328_30_gram141_run32 := by decide +kernel

private theorem box30328_30_gram141_run : box30328_30_gram139_right.bind (run row30328Orientation.signs 35 0x70b5b075b06565838653705365726372653276b1b07153705320321063b8b1a5a175867387536372617260723170532071207210321053b731b765a772b5b1a571a5ba75a175) = box30328_30_gram141_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x70b5b075b06565838653705365726372653276b1b07153705320321063b8b1a5a175867387536372617260723170532071207210321053b731b765a772b5b1a571a5ba75a175 box30328_30_gram141_run0_eq (box30328_30_gram141_run32_eq)

def box30328_30_gram141 : Tree 12 := .close 35 0x70b5b075b06565838653705365726372653276b1b07153705320321063b8b1a5a175867387536372617260723170532071207210321053b731b765a772b5b1a571a5ba75a175
private theorem box30328_30_gram141_checked : box30328_30_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram139_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram141_run (by decide +kernel)

def box30328_30_gram139 : Tree 12 := .split 31 0xb370b073b3a0a372321031b7b073b3a0a372321031b7b073b3a0b073a372a072b052b271a05132707210b3a771a5a372a172721071a5a172327071207210 5 7 (-179766600094222) box30328_30_gram140 box30328_30_gram141
private theorem box30328_30_gram139_checked : box30328_30_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram138_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram139_run box30328_30_gram139_left_eq box30328_30_gram139_right_eq box30328_30_gram140_checked box30328_30_gram141_checked

private def box30328_30_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram138_right.bind (run row30328Orientation.signs 32 0x63b86370865065b0807387535320321053b731b7b0736072b37072b5b073b3a0b250b0736572a372b3a0321031b7a072b052b3a072a0b210b073a372a072b052b3a072a032a0b210b073a372a072b052b271b3a072a071a5b073a051a1207120b3a7a3726372a072327072507230))).map Grid.toRows)
private def box30328_30_gram142_run0 : Option (Grid 12) := box30328_30_gram142_run0Rows.map Grid.ofRows
private theorem box30328_30_gram142_run0_eq : (box30328_30_gram138_right.bind (run row30328Orientation.signs 32 0x63b86370865065b0807387535320321053b731b7b0736072b37072b5b073b3a0b250b0736572a372b3a0321031b7a072b052b3a072a0b210b073a372a072b052b3a072a032a0b210b073a372a072b052b271b3a072a071a5b073a051a1207120b3a7a3726372a072327072507230)) = box30328_30_gram142_run0 := by decide +kernel

private def box30328_30_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram142_run0.bind (run row30328Orientation.signs 23 0x63b86370865065b0807387535320321053b731b7b0736072b37072b5b073b3a0b250b0736572a372b3a0321031b7))).map Grid.toRows)
private def box30328_30_gram142_run32 : Option (Grid 12) := box30328_30_gram142_run32Rows.map Grid.ofRows
private theorem box30328_30_gram142_run32_eq : (box30328_30_gram142_run0.bind (run row30328Orientation.signs 23 0x63b86370865065b0807387535320321053b731b7b0736072b37072b5b073b3a0b250b0736572a372b3a0321031b7)) = box30328_30_gram142_run32 := by decide +kernel

private theorem box30328_30_gram142_run : box30328_30_gram138_right.bind (run row30328Orientation.signs 55 0x63b86370865065b0807387535320321053b731b7b0736072b37072b5b073b3a0b250b0736572a372b3a0321031b7a072b052b3a072a0b210b073a372a072b052b3a072a032a0b210b073a372a072b052b271b3a072a071a5b073a051a1207120b3a7a3726372a072327072507230) = box30328_30_gram142_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x63b86370865065b0807387535320321053b731b7b0736072b37072b5b073b3a0b250b0736572a372b3a0321031b7a072b052b3a072a0b210b073a372a072b052b3a072a032a0b210b073a372a072b052b271b3a072a071a5b073a051a1207120b3a7a3726372a072327072507230 box30328_30_gram142_run0_eq (box30328_30_gram142_run32_eq)

private def box30328_30_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram142_run32 0 0 5 7 (-179766600094222) false).map Grid.toRows)
private def box30328_30_gram142_left : Option (Grid 12) := box30328_30_gram142_leftRows.map Grid.ofRows
private theorem box30328_30_gram142_left_eq : splitChild? row30328Orientation.signs box30328_30_gram142_run32 0 0 5 7 (-179766600094222) false = box30328_30_gram142_left := by decide +kernel

private def box30328_30_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram142_run32 0 0 5 7 (-179766600094222) true).map Grid.toRows)
private def box30328_30_gram142_right : Option (Grid 12) := box30328_30_gram142_rightRows.map Grid.ofRows
private theorem box30328_30_gram142_right_eq : splitChild? row30328Orientation.signs box30328_30_gram142_run32 0 0 5 7 (-179766600094222) true = box30328_30_gram142_right := by decide +kernel

private def box30328_30_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram142_left.bind (run row30328Orientation.signs 32 0x8520827676858675807372638052873263706520321063b882763176876560738653825387326520612063b8827660738653873263708730652063b882b6607386538052637063b882b68653657261726072865082305320321053b731b772b571a580738753))).map Grid.toRows)
private def box30328_30_gram143_run0 : Option (Grid 12) := box30328_30_gram143_run0Rows.map Grid.ofRows
private theorem box30328_30_gram143_run0_eq : (box30328_30_gram142_left.bind (run row30328Orientation.signs 32 0x8520827676858675807372638052873263706520321063b882763176876560738653825387326520612063b8827660738653873263708730652063b882b6607386538052637063b882b68653657261726072865082305320321053b731b772b571a580738753)) = box30328_30_gram143_run0 := by decide +kernel

private def box30328_30_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram143_run0.bind (run row30328Orientation.signs 19 0x8520827676858675807372638052873263706520321063b88276317687656073865382538732))).map Grid.toRows)
private def box30328_30_gram143_run32 : Option (Grid 12) := box30328_30_gram143_run32Rows.map Grid.ofRows
private theorem box30328_30_gram143_run32_eq : (box30328_30_gram143_run0.bind (run row30328Orientation.signs 19 0x8520827676858675807372638052873263706520321063b88276317687656073865382538732)) = box30328_30_gram143_run32 := by decide +kernel

private theorem box30328_30_gram143_run : box30328_30_gram142_left.bind (run row30328Orientation.signs 51 0x8520827676858675807372638052873263706520321063b882763176876560738653825387326520612063b8827660738653873263708730652063b882b6607386538052637063b882b68653657261726072865082305320321053b731b772b571a580738753) = box30328_30_gram143_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x8520827676858675807372638052873263706520321063b882763176876560738653825387326520612063b8827660738653873263708730652063b882b6607386538052637063b882b68653657261726072865082305320321053b731b772b571a580738753 box30328_30_gram143_run0_eq (box30328_30_gram143_run32_eq)

def box30328_30_gram143 : Tree 12 := .close 51 0x8520827676858675807372638052873263706520321063b882763176876560738653825387326520612063b8827660738653873263708730652063b882b6607386538052637063b882b68653657261726072865082305320321053b731b772b571a580738753
private theorem box30328_30_gram143_checked : box30328_30_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram142_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram143_run (by decide +kernel)

private def box30328_30_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram142_right.bind (run row30328Orientation.signs 29 0x327676b572b563858675b265658363728732763265325310321063b882b686538650315053207210321053b731b7b1a571a5ba75a17580738753))).map Grid.toRows)
private def box30328_30_gram144_run0 : Option (Grid 12) := box30328_30_gram144_run0Rows.map Grid.ofRows
private theorem box30328_30_gram144_run0_eq : (box30328_30_gram142_right.bind (run row30328Orientation.signs 29 0x327676b572b563858675b265658363728732763265325310321063b882b686538650315053207210321053b731b7b1a571a5ba75a17580738753)) = box30328_30_gram144_run0 := by decide +kernel

private theorem box30328_30_gram144_run : box30328_30_gram142_right.bind (run row30328Orientation.signs 29 0x327676b572b563858675b265658363728732763265325310321063b882b686538650315053207210321053b731b7b1a571a5ba75a17580738753) = box30328_30_gram144_run0 :=
  box30328_30_gram144_run0_eq

def box30328_30_gram144 : Tree 12 := .close 29 0x327676b572b563858675b265658363728732763265325310321063b882b686538650315053207210321053b731b7b1a571a5ba75a17580738753
private theorem box30328_30_gram144_checked : box30328_30_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram142_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram144_run (by decide +kernel)

def box30328_30_gram142 : Tree 12 := .split 55 0x63b86370865065b0807387535320321053b731b7b0736072b37072b5b073b3a0b250b0736572a372b3a0321031b7a072b052b3a072a0b210b073a372a072b052b3a072a032a0b210b073a372a072b052b271b3a072a071a5b073a051a1207120b3a7a3726372a072327072507230 5 7 (-179766600094222) box30328_30_gram143 box30328_30_gram144
private theorem box30328_30_gram142_checked : box30328_30_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram138_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram142_run box30328_30_gram142_left_eq box30328_30_gram142_right_eq box30328_30_gram143_checked box30328_30_gram144_checked

def box30328_30_gram138 : Tree 12 := .split 5 0x3120b0524251a0512150 0 7 (108467895340888) box30328_30_gram139 box30328_30_gram142
private theorem box30328_30_gram138_checked : box30328_30_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram138_run box30328_30_gram138_left_eq box30328_30_gram138_right_eq box30328_30_gram139_checked box30328_30_gram142_checked

def box30328_30_gram134 : Tree 12 := .split 6 0x71a5327072b5a1b5b2a5ba75 0 5 (108467895340888) box30328_30_gram135 box30328_30_gram138
theorem box30328_30_gram134_checked : box30328_30_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram100_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram134_run box30328_30_gram134_left_eq box30328_30_gram134_right_eq box30328_30_gram135_checked box30328_30_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

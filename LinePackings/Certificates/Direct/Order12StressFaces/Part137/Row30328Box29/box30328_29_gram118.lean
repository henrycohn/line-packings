module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram90_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram118_run0 : Option (Grid 12) := box30328_29_gram118_run0Rows.map Grid.ofRows
private theorem box30328_29_gram118_run0_eq : (box30328_29_gram90_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_29_gram118_run0 := by decide +kernel

private theorem box30328_29_gram118_run : box30328_29_gram90_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_29_gram118_run0 :=
  box30328_29_gram118_run0_eq

private def box30328_29_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram118_run0 0 0 0 5 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram118_left : Option (Grid 12) := box30328_29_gram118_leftRows.map Grid.ofRows
private theorem box30328_29_gram118_left_eq : splitChild? row30328Orientation.signs box30328_29_gram118_run0 0 0 0 5 (108078129635756) false = box30328_29_gram118_left := by decide +kernel

private def box30328_29_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram118_run0 0 0 0 5 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram118_right : Option (Grid 12) := box30328_29_gram118_rightRows.map Grid.ofRows
private theorem box30328_29_gram118_right_eq : splitChild? row30328Orientation.signs box30328_29_gram118_run0 0 0 0 5 (108078129635756) true = box30328_29_gram118_right := by decide +kernel

private def box30328_29_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram118_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_29_gram119_run0 : Option (Grid 12) := box30328_29_gram119_run0Rows.map Grid.ofRows
private theorem box30328_29_gram119_run0_eq : (box30328_29_gram118_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_29_gram119_run0 := by decide +kernel

private theorem box30328_29_gram119_run : box30328_29_gram118_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_29_gram119_run0 :=
  box30328_29_gram119_run0_eq

private def box30328_29_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram119_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram119_left : Option (Grid 12) := box30328_29_gram119_leftRows.map Grid.ofRows
private theorem box30328_29_gram119_left_eq : splitChild? row30328Orientation.signs box30328_29_gram119_run0 0 0 0 7 (108078129635756) false = box30328_29_gram119_left := by decide +kernel

private def box30328_29_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram119_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram119_right : Option (Grid 12) := box30328_29_gram119_rightRows.map Grid.ofRows
private theorem box30328_29_gram119_right_eq : splitChild? row30328Orientation.signs box30328_29_gram119_run0 0 0 0 7 (108078129635756) true = box30328_29_gram119_right := by decide +kernel

private def box30328_29_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram119_left.bind (run row30328Orientation.signs 32 0x72507286827687538653825372536372635265b0537082305320321053b7b0738073317031b76072b3a0b073b3a2a372a072b052b271a05132703120721071a5a172327071207210))).map Grid.toRows)
private def box30328_29_gram120_run0 : Option (Grid 12) := box30328_29_gram120_run0Rows.map Grid.ofRows
private theorem box30328_29_gram120_run0_eq : (box30328_29_gram119_left.bind (run row30328Orientation.signs 32 0x72507286827687538653825372536372635265b0537082305320321053b7b0738073317031b76072b3a0b073b3a2a372a072b052b271a05132703120721071a5a172327071207210)) = box30328_29_gram120_run0 := by decide +kernel

private def box30328_29_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram120_run0.bind (run row30328Orientation.signs 4 0x7250728682768753))).map Grid.toRows)
private def box30328_29_gram120_run32 : Option (Grid 12) := box30328_29_gram120_run32Rows.map Grid.ofRows
private theorem box30328_29_gram120_run32_eq : (box30328_29_gram120_run0.bind (run row30328Orientation.signs 4 0x7250728682768753)) = box30328_29_gram120_run32 := by decide +kernel

private theorem box30328_29_gram120_run : box30328_29_gram119_left.bind (run row30328Orientation.signs 36 0x72507286827687538653825372536372635265b0537082305320321053b7b0738073317031b76072b3a0b073b3a2a372a072b052b271a05132703120721071a5a172327071207210) = box30328_29_gram120_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x72507286827687538653825372536372635265b0537082305320321053b7b0738073317031b76072b3a0b073b3a2a372a072b052b271a05132703120721071a5a172327071207210 box30328_29_gram120_run0_eq (box30328_29_gram120_run32_eq)

def box30328_29_gram120 : Tree 12 := .close 36 0x72507286827687538653825372536372635265b0537082305320321053b7b0738073317031b76072b3a0b073b3a2a372a072b052b271a05132703120721071a5a172327071207210
private theorem box30328_29_gram120_checked : box30328_29_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram119_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram120_run (by decide +kernel)

private def box30328_29_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram119_right.bind (run row30328Orientation.signs 32 0x327672b576856385b265658385637263865363728732763265325320321063b853b782b672b58653637265b0b3708650b2503150632053203120321053b7b0738073b052605265b0b3a0315053203120b210321053b731b7b073b052b3a0b210b073a372a0726072b052b271b3a032707120721071a5b073a372a05172a0a12071203120b3a7a372a072327072507230))).map Grid.toRows)
private def box30328_29_gram121_run0 : Option (Grid 12) := box30328_29_gram121_run0Rows.map Grid.ofRows
private theorem box30328_29_gram121_run0_eq : (box30328_29_gram119_right.bind (run row30328Orientation.signs 32 0x327672b576856385b265658385637263865363728732763265325320321063b853b782b672b58653637265b0b3708650b2503150632053203120321053b7b0738073b052605265b0b3a0315053203120b210321053b731b7b073b052b3a0b210b073a372a0726072b052b271b3a032707120721071a5b073a372a05172a0a12071203120b3a7a372a072327072507230)) = box30328_29_gram121_run0 := by decide +kernel

private def box30328_29_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram121_run0.bind (run row30328Orientation.signs 32 0x327672b576856385b265658385637263865363728732763265325320321063b853b782b672b58653637265b0b3708650b2503150632053203120321053b7b0738073b052605265b0b3a0315053203120))).map Grid.toRows)
private def box30328_29_gram121_run32 : Option (Grid 12) := box30328_29_gram121_run32Rows.map Grid.ofRows
private theorem box30328_29_gram121_run32_eq : (box30328_29_gram121_run0.bind (run row30328Orientation.signs 32 0x327672b576856385b265658385637263865363728732763265325320321063b853b782b672b58653637265b0b3708650b2503150632053203120321053b7b0738073b052605265b0b3a0315053203120)) = box30328_29_gram121_run32 := by decide +kernel

private def box30328_29_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram121_run32.bind (run row30328Orientation.signs 8 0x327672b576856385b265658385637263))).map Grid.toRows)
private def box30328_29_gram121_run64 : Option (Grid 12) := box30328_29_gram121_run64Rows.map Grid.ofRows
private theorem box30328_29_gram121_run64_eq : (box30328_29_gram121_run32.bind (run row30328Orientation.signs 8 0x327672b576856385b265658385637263)) = box30328_29_gram121_run64 := by decide +kernel

private theorem box30328_29_gram121_run : box30328_29_gram119_right.bind (run row30328Orientation.signs 72 0x327672b576856385b265658385637263865363728732763265325320321063b853b782b672b58653637265b0b3708650b2503150632053203120321053b7b0738073b052605265b0b3a0315053203120b210321053b731b7b073b052b3a0b210b073a372a0726072b052b271b3a032707120721071a5b073a372a05172a0a12071203120b3a7a372a072327072507230) = box30328_29_gram121_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x327672b576856385b265658385637263865363728732763265325320321063b853b782b672b58653637265b0b3708650b2503150632053203120321053b7b0738073b052605265b0b3a0315053203120b210321053b731b7b073b052b3a0b210b073a372a0726072b052b271b3a032707120721071a5b073a372a05172a0a12071203120b3a7a372a072327072507230 box30328_29_gram121_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x327672b576856385b265658385637263865363728732763265325320321063b853b782b672b58653637265b0b3708650b2503150632053203120321053b7b0738073b052605265b0b3a0315053203120 box30328_29_gram121_run32_eq (box30328_29_gram121_run64_eq))

def box30328_29_gram121 : Tree 12 := .close 72 0x327672b576856385b265658385637263865363728732763265325320321063b853b782b672b58653637265b0b3708650b2503150632053203120321053b7b0738073b052605265b0b3a0315053203120b210321053b731b7b073b052b3a0b210b073a372a0726072b052b271b3a032707120721071a5b073a372a05172a0a12071203120b3a7a372a072327072507230
private theorem box30328_29_gram121_checked : box30328_29_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram119_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram121_run (by decide +kernel)

def box30328_29_gram119 : Tree 12 := .split 3 0xb052a0512150 0 7 (108078129635756) box30328_29_gram120 box30328_29_gram121
private theorem box30328_29_gram119_checked : box30328_29_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram118_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram119_run box30328_29_gram119_left_eq box30328_29_gram119_right_eq box30328_29_gram120_checked box30328_29_gram121_checked

private def box30328_29_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram118_right.bind (run row30328Orientation.signs 3 0x3120a0512150))).map Grid.toRows)
private def box30328_29_gram122_run0 : Option (Grid 12) := box30328_29_gram122_run0Rows.map Grid.ofRows
private theorem box30328_29_gram122_run0_eq : (box30328_29_gram118_right.bind (run row30328Orientation.signs 3 0x3120a0512150)) = box30328_29_gram122_run0 := by decide +kernel

private theorem box30328_29_gram122_run : box30328_29_gram118_right.bind (run row30328Orientation.signs 3 0x3120a0512150) = box30328_29_gram122_run0 :=
  box30328_29_gram122_run0_eq

private def box30328_29_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram122_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram122_left : Option (Grid 12) := box30328_29_gram122_leftRows.map Grid.ofRows
private theorem box30328_29_gram122_left_eq : splitChild? row30328Orientation.signs box30328_29_gram122_run0 0 0 0 7 (108078129635756) false = box30328_29_gram122_left := by decide +kernel

private def box30328_29_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram122_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram122_right : Option (Grid 12) := box30328_29_gram122_rightRows.map Grid.ofRows
private theorem box30328_29_gram122_right_eq : splitChild? row30328Orientation.signs box30328_29_gram122_run0 0 0 0 7 (108078129635756) true = box30328_29_gram122_right := by decide +kernel

private def box30328_29_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram122_left.bind (run row30328Orientation.signs 25 0xb37053b7b073b3a0a372321031b7b073b3a071a5b073b3a2a372a072b052b271a0513270a120721071a5a172a07271207210))).map Grid.toRows)
private def box30328_29_gram123_run0 : Option (Grid 12) := box30328_29_gram123_run0Rows.map Grid.ofRows
private theorem box30328_29_gram123_run0_eq : (box30328_29_gram122_left.bind (run row30328Orientation.signs 25 0xb37053b7b073b3a0a372321031b7b073b3a071a5b073b3a2a372a072b052b271a0513270a120721071a5a172a07271207210)) = box30328_29_gram123_run0 := by decide +kernel

private theorem box30328_29_gram123_run : box30328_29_gram122_left.bind (run row30328Orientation.signs 25 0xb37053b7b073b3a0a372321031b7b073b3a071a5b073b3a2a372a072b052b271a0513270a120721071a5a172a07271207210) = box30328_29_gram123_run0 :=
  box30328_29_gram123_run0_eq

private def box30328_29_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram123_run0 0 0 5 7 (-179373169228637) false).map Grid.toRows)
private def box30328_29_gram123_left : Option (Grid 12) := box30328_29_gram123_leftRows.map Grid.ofRows
private theorem box30328_29_gram123_left_eq : splitChild? row30328Orientation.signs box30328_29_gram123_run0 0 0 5 7 (-179373169228637) false = box30328_29_gram123_left := by decide +kernel

private def box30328_29_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram123_run0 0 0 5 7 (-179373169228637) true).map Grid.toRows)
private def box30328_29_gram123_right : Option (Grid 12) := box30328_29_gram123_rightRows.map Grid.ofRows
private theorem box30328_29_gram123_right_eq : splitChild? row30328Orientation.signs box30328_29_gram123_run0 0 0 5 7 (-179373169228637) true = box30328_29_gram123_right := by decide +kernel

private def box30328_29_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram123_left.bind (run row30328Orientation.signs 32 0x856086508520658760878276807676858765807387626052873286327632653263b882b665838653653263b88253637286a0532032108073a8538753a672a072607231708230532072103210a3b753b731b7a8b572b571a5ba7580738753))).map Grid.toRows)
private def box30328_29_gram124_run0 : Option (Grid 12) := box30328_29_gram124_run0Rows.map Grid.ofRows
private theorem box30328_29_gram124_run0_eq : (box30328_29_gram123_left.bind (run row30328Orientation.signs 32 0x856086508520658760878276807676858765807387626052873286327632653263b882b665838653653263b88253637286a0532032108073a8538753a672a072607231708230532072103210a3b753b731b7a8b572b571a5ba7580738753)) = box30328_29_gram124_run0 := by decide +kernel

private def box30328_29_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram124_run0.bind (run row30328Orientation.signs 15 0x856086508520658760878276807676858765807387626052873286327632))).map Grid.toRows)
private def box30328_29_gram124_run32 : Option (Grid 12) := box30328_29_gram124_run32Rows.map Grid.ofRows
private theorem box30328_29_gram124_run32_eq : (box30328_29_gram124_run0.bind (run row30328Orientation.signs 15 0x856086508520658760878276807676858765807387626052873286327632)) = box30328_29_gram124_run32 := by decide +kernel

private theorem box30328_29_gram124_run : box30328_29_gram123_left.bind (run row30328Orientation.signs 47 0x856086508520658760878276807676858765807387626052873286327632653263b882b665838653653263b88253637286a0532032108073a8538753a672a072607231708230532072103210a3b753b731b7a8b572b571a5ba7580738753) = box30328_29_gram124_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x856086508520658760878276807676858765807387626052873286327632653263b882b665838653653263b88253637286a0532032108073a8538753a672a072607231708230532072103210a3b753b731b7a8b572b571a5ba7580738753 box30328_29_gram124_run0_eq (box30328_29_gram124_run32_eq)

def box30328_29_gram124 : Tree 12 := .close 47 0x856086508520658760878276807676858765807387626052873286327632653263b882b665838653653263b88253637286a0532032108073a8538753a672a072607231708230532072103210a3b753b731b7a8b572b571a5ba7580738753
private theorem box30328_29_gram124_checked : box30328_29_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram123_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram124_run (by decide +kernel)

private def box30328_29_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram123_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075))).map Grid.toRows)
private def box30328_29_gram125_run0 : Option (Grid 12) := box30328_29_gram125_run0Rows.map Grid.ofRows
private theorem box30328_29_gram125_run0_eq : (box30328_29_gram123_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075)) = box30328_29_gram125_run0 := by decide +kernel

private theorem box30328_29_gram125_run : box30328_29_gram123_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075) = box30328_29_gram125_run0 :=
  box30328_29_gram125_run0_eq

def box30328_29_gram125 : Tree 12 := .close 4 0xb0a5ba75b075a075
private theorem box30328_29_gram125_checked : box30328_29_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram123_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram125_run (by decide +kernel)

def box30328_29_gram123 : Tree 12 := .split 25 0xb37053b7b073b3a0a372321031b7b073b3a071a5b073b3a2a372a072b052b271a0513270a120721071a5a172a07271207210 5 7 (-179373169228637) box30328_29_gram124 box30328_29_gram125
private theorem box30328_29_gram123_checked : box30328_29_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram122_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram123_run box30328_29_gram123_left_eq box30328_29_gram123_right_eq box30328_29_gram124_checked box30328_29_gram125_checked

private def box30328_29_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram122_right.bind (run row30328Orientation.signs 32 0x63b882b66073865363708730652063b880b66073865363b8865365b06370865063b8607265b0865072b5807387536572607265b0b2505320321053b731b772b5b073b370b250b0736072b3a0a372a072b052b210321031b7b073b3a072a0a372a072b052b2713270721071a5b073a051a1207120b3a7a3726372a072327072507230))).map Grid.toRows)
private def box30328_29_gram126_run0 : Option (Grid 12) := box30328_29_gram126_run0Rows.map Grid.ofRows
private theorem box30328_29_gram126_run0_eq : (box30328_29_gram122_right.bind (run row30328Orientation.signs 32 0x63b882b66073865363708730652063b880b66073865363b8865365b06370865063b8607265b0865072b5807387536572607265b0b2505320321053b731b772b5b073b370b250b0736072b3a0a372a072b052b210321031b7b073b3a072a0a372a072b052b2713270721071a5b073a051a1207120b3a7a3726372a072327072507230)) = box30328_29_gram126_run0 := by decide +kernel

private def box30328_29_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram126_run0.bind (run row30328Orientation.signs 32 0x63b882b66073865363708730652063b880b66073865363b8865365b06370865063b8607265b0865072b5807387536572607265b0b2505320321053b731b772b5b073))).map Grid.toRows)
private def box30328_29_gram126_run32 : Option (Grid 12) := box30328_29_gram126_run32Rows.map Grid.ofRows
private theorem box30328_29_gram126_run32_eq : (box30328_29_gram126_run0.bind (run row30328Orientation.signs 32 0x63b882b66073865363708730652063b880b66073865363b8865365b06370865063b8607265b0865072b5807387536572607265b0b2505320321053b731b772b5b073)) = box30328_29_gram126_run32 := by decide +kernel

private def box30328_29_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram126_run32.bind (run row30328Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30328_29_gram126_run64 : Option (Grid 12) := box30328_29_gram126_run64Rows.map Grid.ofRows
private theorem box30328_29_gram126_run64_eq : (box30328_29_gram126_run32.bind (run row30328Orientation.signs 1 0x63b8)) = box30328_29_gram126_run64 := by decide +kernel

private theorem box30328_29_gram126_run : box30328_29_gram122_right.bind (run row30328Orientation.signs 65 0x63b882b66073865363708730652063b880b66073865363b8865365b06370865063b8607265b0865072b5807387536572607265b0b2505320321053b731b772b5b073b370b250b0736072b3a0a372a072b052b210321031b7b073b3a072a0a372a072b052b2713270721071a5b073a051a1207120b3a7a3726372a072327072507230) = box30328_29_gram126_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x63b882b66073865363708730652063b880b66073865363b8865365b06370865063b8607265b0865072b5807387536572607265b0b2505320321053b731b772b5b073b370b250b0736072b3a0a372a072b052b210321031b7b073b3a072a0a372a072b052b2713270721071a5b073a051a1207120b3a7a3726372a072327072507230 box30328_29_gram126_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x63b882b66073865363708730652063b880b66073865363b8865365b06370865063b8607265b0865072b5807387536572607265b0b2505320321053b731b772b5b073 box30328_29_gram126_run32_eq (box30328_29_gram126_run64_eq))

private def box30328_29_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram126_run64 0 0 5 7 (-179373169228637) false).map Grid.toRows)
private def box30328_29_gram126_left : Option (Grid 12) := box30328_29_gram126_leftRows.map Grid.ofRows
private theorem box30328_29_gram126_left_eq : splitChild? row30328Orientation.signs box30328_29_gram126_run64 0 0 5 7 (-179373169228637) false = box30328_29_gram126_left := by decide +kernel

private def box30328_29_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram126_run64 0 0 5 7 (-179373169228637) true).map Grid.toRows)
private def box30328_29_gram126_right : Option (Grid 12) := box30328_29_gram126_rightRows.map Grid.ofRows
private theorem box30328_29_gram126_right_eq : splitChild? row30328Orientation.signs box30328_29_gram126_run64 0 0 5 7 (-179373169228637) true = box30328_29_gram126_right := by decide +kernel

private def box30328_29_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram126_left.bind (run row30328Orientation.signs 26 0x852082768073726386535382637280528732321063b853b78276317672b571a58765865382536572617287326370726065206120))).map Grid.toRows)
private def box30328_29_gram127_run0 : Option (Grid 12) := box30328_29_gram127_run0Rows.map Grid.ofRows
private theorem box30328_29_gram127_run0_eq : (box30328_29_gram126_left.bind (run row30328Orientation.signs 26 0x852082768073726386535382637280528732321063b853b78276317672b571a58765865382536572617287326370726065206120)) = box30328_29_gram127_run0 := by decide +kernel

private theorem box30328_29_gram127_run : box30328_29_gram126_left.bind (run row30328Orientation.signs 26 0x852082768073726386535382637280528732321063b853b78276317672b571a58765865382536572617287326370726065206120) = box30328_29_gram127_run0 :=
  box30328_29_gram127_run0_eq

def box30328_29_gram127 : Tree 12 := .close 26 0x852082768073726386535382637280528732321063b853b78276317672b571a58765865382536572617287326370726065206120
private theorem box30328_29_gram127_checked : box30328_29_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram126_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram127_run (by decide +kernel)

private def box30328_29_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram126_right.bind (run row30328Orientation.signs 32 0x508685768076768586758765658380736073856353826372607287327632853272606520321063b853b78276317671a587656073865382536172607287326370726065206120))).map Grid.toRows)
private def box30328_29_gram128_run0 : Option (Grid 12) := box30328_29_gram128_run0Rows.map Grid.ofRows
private theorem box30328_29_gram128_run0_eq : (box30328_29_gram126_right.bind (run row30328Orientation.signs 32 0x508685768076768586758765658380736073856353826372607287327632853272606520321063b853b78276317671a587656073865382536172607287326370726065206120)) = box30328_29_gram128_run0 := by decide +kernel

private def box30328_29_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram128_run0.bind (run row30328Orientation.signs 3 0x508685768076))).map Grid.toRows)
private def box30328_29_gram128_run32 : Option (Grid 12) := box30328_29_gram128_run32Rows.map Grid.ofRows
private theorem box30328_29_gram128_run32_eq : (box30328_29_gram128_run0.bind (run row30328Orientation.signs 3 0x508685768076)) = box30328_29_gram128_run32 := by decide +kernel

private theorem box30328_29_gram128_run : box30328_29_gram126_right.bind (run row30328Orientation.signs 35 0x508685768076768586758765658380736073856353826372607287327632853272606520321063b853b78276317671a587656073865382536172607287326370726065206120) = box30328_29_gram128_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x508685768076768586758765658380736073856353826372607287327632853272606520321063b853b78276317671a587656073865382536172607287326370726065206120 box30328_29_gram128_run0_eq (box30328_29_gram128_run32_eq)

def box30328_29_gram128 : Tree 12 := .close 35 0x508685768076768586758765658380736073856353826372607287327632853272606520321063b853b78276317671a587656073865382536172607287326370726065206120
private theorem box30328_29_gram128_checked : box30328_29_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram126_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram128_run (by decide +kernel)

def box30328_29_gram126 : Tree 12 := .split 65 0x63b882b66073865363708730652063b880b66073865363b8865365b06370865063b8607265b0865072b5807387536572607265b0b2505320321053b731b772b5b073b370b250b0736072b3a0a372a072b052b210321031b7b073b3a072a0a372a072b052b2713270721071a5b073a051a1207120b3a7a3726372a072327072507230 5 7 (-179373169228637) box30328_29_gram127 box30328_29_gram128
private theorem box30328_29_gram126_checked : box30328_29_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram122_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram126_run box30328_29_gram126_left_eq box30328_29_gram126_right_eq box30328_29_gram127_checked box30328_29_gram128_checked

def box30328_29_gram122 : Tree 12 := .split 3 0x3120a0512150 0 7 (108078129635756) box30328_29_gram123 box30328_29_gram126
private theorem box30328_29_gram122_checked : box30328_29_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram118_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram122_run box30328_29_gram122_left_eq box30328_29_gram122_right_eq box30328_29_gram123_checked box30328_29_gram126_checked

def box30328_29_gram118 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (108078129635756) box30328_29_gram119 box30328_29_gram122
theorem box30328_29_gram118_checked : box30328_29_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram90_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram118_run box30328_29_gram118_left_eq box30328_29_gram118_right_eq box30328_29_gram119_checked box30328_29_gram122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram72_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram96_run0 : Option (Grid 12) := box30328_27_gram96_run0Rows.map Grid.ofRows
private theorem box30328_27_gram96_run0_eq : (box30328_27_gram72_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_27_gram96_run0 := by decide +kernel

private theorem box30328_27_gram96_run : box30328_27_gram72_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_27_gram96_run0 :=
  box30328_27_gram96_run0_eq

private def box30328_27_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram96_run0 0 0 0 5 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram96_left : Option (Grid 12) := box30328_27_gram96_leftRows.map Grid.ofRows
private theorem box30328_27_gram96_left_eq : splitChild? row30328Orientation.signs box30328_27_gram96_run0 0 0 0 5 (107299416468302) false = box30328_27_gram96_left := by decide +kernel

private def box30328_27_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram96_run0 0 0 0 5 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram96_right : Option (Grid 12) := box30328_27_gram96_rightRows.map Grid.ofRows
private theorem box30328_27_gram96_right_eq : splitChild? row30328Orientation.signs box30328_27_gram96_run0 0 0 0 5 (107299416468302) true = box30328_27_gram96_right := by decide +kernel

private def box30328_27_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram96_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_27_gram97_run0 : Option (Grid 12) := box30328_27_gram97_run0Rows.map Grid.ofRows
private theorem box30328_27_gram97_run0_eq : (box30328_27_gram96_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_27_gram97_run0 := by decide +kernel

private theorem box30328_27_gram97_run : box30328_27_gram96_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_27_gram97_run0 :=
  box30328_27_gram97_run0_eq

private def box30328_27_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram97_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram97_left : Option (Grid 12) := box30328_27_gram97_leftRows.map Grid.ofRows
private theorem box30328_27_gram97_left_eq : splitChild? row30328Orientation.signs box30328_27_gram97_run0 0 0 0 7 (107299416468302) false = box30328_27_gram97_left := by decide +kernel

private def box30328_27_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram97_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram97_right : Option (Grid 12) := box30328_27_gram97_rightRows.map Grid.ofRows
private theorem box30328_27_gram97_right_eq : splitChild? row30328Orientation.signs box30328_27_gram97_run0 0 0 0 7 (107299416468302) true = box30328_27_gram97_right := by decide +kernel

private def box30328_27_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram97_left.bind (run row30328Orientation.signs 27 0xa075a0727532507172515370715071305320321053b7b3a0317071203120a3723172a072b052b271a0513270721071a5a17271207210))).map Grid.toRows)
private def box30328_27_gram98_run0 : Option (Grid 12) := box30328_27_gram98_run0Rows.map Grid.ofRows
private theorem box30328_27_gram98_run0_eq : (box30328_27_gram97_left.bind (run row30328Orientation.signs 27 0xa075a0727532507172515370715071305320321053b7b3a0317071203120a3723172a072b052b271a0513270721071a5a17271207210)) = box30328_27_gram98_run0 := by decide +kernel

private theorem box30328_27_gram98_run : box30328_27_gram97_left.bind (run row30328Orientation.signs 27 0xa075a0727532507172515370715071305320321053b7b3a0317071203120a3723172a072b052b271a0513270721071a5a17271207210) = box30328_27_gram98_run0 :=
  box30328_27_gram98_run0_eq

def box30328_27_gram98 : Tree 12 := .close 27 0xa075a0727532507172515370715071305320321053b7b3a0317071203120a3723172a072b052b271a0513270721071a5a17271207210
private theorem box30328_27_gram98_checked : box30328_27_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram97_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram98_run (by decide +kernel)

private def box30328_27_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram97_right.bind (run row30328Orientation.signs 32 0x87628732763263b882b6b26565838253637286b0865053203210805365b03150823053203120b210321053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051b3a0a1207120b0738073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_27_gram99_run0 : Option (Grid 12) := box30328_27_gram99_run0Rows.map Grid.ofRows
private theorem box30328_27_gram99_run0_eq : (box30328_27_gram97_right.bind (run row30328Orientation.signs 32 0x87628732763263b882b6b26565838253637286b0865053203210805365b03150823053203120b210321053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051b3a0a1207120b0738073b3a2a372a072327072507230)) = box30328_27_gram99_run0 := by decide +kernel

private def box30328_27_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram99_run0.bind (run row30328Orientation.signs 14 0x87628732763263b882b6b26565838253637286b08650532032108053))).map Grid.toRows)
private def box30328_27_gram99_run32 : Option (Grid 12) := box30328_27_gram99_run32Rows.map Grid.ofRows
private theorem box30328_27_gram99_run32_eq : (box30328_27_gram99_run0.bind (run row30328Orientation.signs 14 0x87628732763263b882b6b26565838253637286b08650532032108053)) = box30328_27_gram99_run32 := by decide +kernel

private theorem box30328_27_gram99_run : box30328_27_gram97_right.bind (run row30328Orientation.signs 46 0x87628732763263b882b6b26565838253637286b0865053203210805365b03150823053203120b210321053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051b3a0a1207120b0738073b3a2a372a072327072507230) = box30328_27_gram99_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x87628732763263b882b6b26565838253637286b0865053203210805365b03150823053203120b210321053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051b3a0a1207120b0738073b3a2a372a072327072507230 box30328_27_gram99_run0_eq (box30328_27_gram99_run32_eq)

def box30328_27_gram99 : Tree 12 := .close 46 0x87628732763263b882b6b26565838253637286b0865053203210805365b03150823053203120b210321053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051b3a0a1207120b0738073b3a2a372a072327072507230
private theorem box30328_27_gram99_checked : box30328_27_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram97_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram99_run (by decide +kernel)

def box30328_27_gram97 : Tree 12 := .split 3 0xb052a0512150 0 7 (107299416468302) box30328_27_gram98 box30328_27_gram99
private theorem box30328_27_gram97_checked : box30328_27_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram96_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram97_run box30328_27_gram97_left_eq box30328_27_gram97_right_eq box30328_27_gram98_checked box30328_27_gram99_checked

private def box30328_27_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram96_right.bind (run row30328Orientation.signs 4 0xb0524251a0512150))).map Grid.toRows)
private def box30328_27_gram100_run0 : Option (Grid 12) := box30328_27_gram100_run0Rows.map Grid.ofRows
private theorem box30328_27_gram100_run0_eq : (box30328_27_gram96_right.bind (run row30328Orientation.signs 4 0xb0524251a0512150)) = box30328_27_gram100_run0 := by decide +kernel

private theorem box30328_27_gram100_run : box30328_27_gram96_right.bind (run row30328Orientation.signs 4 0xb0524251a0512150) = box30328_27_gram100_run0 :=
  box30328_27_gram100_run0_eq

private def box30328_27_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram100_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram100_left : Option (Grid 12) := box30328_27_gram100_leftRows.map Grid.ofRows
private theorem box30328_27_gram100_left_eq : splitChild? row30328Orientation.signs box30328_27_gram100_run0 0 0 0 7 (107299416468302) false = box30328_27_gram100_left := by decide +kernel

private def box30328_27_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram100_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram100_right : Option (Grid 12) := box30328_27_gram100_rightRows.map Grid.ofRows
private theorem box30328_27_gram100_right_eq : splitChild? row30328Orientation.signs box30328_27_gram100_run0 0 0 0 7 (107299416468302) true = box30328_27_gram100_right := by decide +kernel

private def box30328_27_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram100_left.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a2a4826382538243828672a8328732643242716431748064a963b880b68276748380738653a25360528732a6326532a4324231403163b843b882b66583867363a2a37287624271741086ba87a3a853a2538253a372637261728230713053203210a8b753b7807387534031b37031705320321053b731b7b073b3a072b5b073b3a2a372a072b05274b1b271a05132703120721071a5a172327071207210))).map Grid.toRows)
private def box30328_27_gram101_run0 : Option (Grid 12) := box30328_27_gram101_run0Rows.map Grid.ofRows
private theorem box30328_27_gram101_run0_eq : (box30328_27_gram100_left.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a2a4826382538243828672a8328732643242716431748064a963b880b68276748380738653a25360528732a6326532a4324231403163b843b882b66583867363a2a37287624271741086ba87a3a853a2538253a372637261728230713053203210a8b753b7807387534031b37031705320321053b731b7b073b3a072b5b073b3a2a372a072b05274b1b271a05132703120721071a5a172327071207210)) = box30328_27_gram101_run0 := by decide +kernel

private def box30328_27_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram101_run0.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a2a4826382538243828672a8328732643242716431748064a963b880b68276748380738653a25360528732a6326532a4324231403163b843b882b66583867363a2a37287624271741086ba87a3a853a2538253a3726372617282307130))).map Grid.toRows)
private def box30328_27_gram101_run32 : Option (Grid 12) := box30328_27_gram101_run32Rows.map Grid.ofRows
private theorem box30328_27_gram101_run32_eq : (box30328_27_gram101_run0.bind (run row30328Orientation.signs 32 0xa28442a34263a853a25343a2a4826382538243828672a8328732643242716431748064a963b880b68276748380738653a25360528732a6326532a4324231403163b843b882b66583867363a2a37287624271741086ba87a3a853a2538253a3726372617282307130)) = box30328_27_gram101_run32 := by decide +kernel

private def box30328_27_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram101_run32.bind (run row30328Orientation.signs 20 0xa28442a34263a853a25343a2a4826382538243828672a8328732643242716431748064a963b880b6))).map Grid.toRows)
private def box30328_27_gram101_run64 : Option (Grid 12) := box30328_27_gram101_run64Rows.map Grid.ofRows
private theorem box30328_27_gram101_run64_eq : (box30328_27_gram101_run32.bind (run row30328Orientation.signs 20 0xa28442a34263a853a25343a2a4826382538243828672a8328732643242716431748064a963b880b6)) = box30328_27_gram101_run64 := by decide +kernel

private theorem box30328_27_gram101_run : box30328_27_gram100_left.bind (run row30328Orientation.signs 84 0xa28442a34263a853a25343a2a4826382538243828672a8328732643242716431748064a963b880b68276748380738653a25360528732a6326532a4324231403163b843b882b66583867363a2a37287624271741086ba87a3a853a2538253a372637261728230713053203210a8b753b7807387534031b37031705320321053b731b7b073b3a072b5b073b3a2a372a072b05274b1b271a05132703120721071a5a172327071207210) = box30328_27_gram101_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0xa28442a34263a853a25343a2a4826382538243828672a8328732643242716431748064a963b880b68276748380738653a25360528732a6326532a4324231403163b843b882b66583867363a2a37287624271741086ba87a3a853a2538253a372637261728230713053203210a8b753b7807387534031b37031705320321053b731b7b073b3a072b5b073b3a2a372a072b05274b1b271a05132703120721071a5a172327071207210 box30328_27_gram101_run0_eq (run_from_eq row30328Orientation.signs 32 20 0xa28442a34263a853a25343a2a4826382538243828672a8328732643242716431748064a963b880b68276748380738653a25360528732a6326532a4324231403163b843b882b66583867363a2a37287624271741086ba87a3a853a2538253a3726372617282307130 box30328_27_gram101_run32_eq (box30328_27_gram101_run64_eq))

def box30328_27_gram101 : Tree 12 := .close 84 0xa28442a34263a853a25343a2a4826382538243828672a8328732643242716431748064a963b880b68276748380738653a25360528732a6326532a4324231403163b843b882b66583867363a2a37287624271741086ba87a3a853a2538253a372637261728230713053203210a8b753b7807387534031b37031705320321053b731b7b073b3a072b5b073b3a2a372a072b05274b1b271a05132703120721071a5a172327071207210
private theorem box30328_27_gram101_checked : box30328_27_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram100_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram101_run (by decide +kernel)

private def box30328_27_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram100_right.bind (run row30328Orientation.signs 32 0x8520827676856583807372638653538280528732637076206520321063b8827631768765658360737263865382538732637087306520612063b882b680b660738653653263b8865365b0637063b86072605265b0865072b5807387535320b210321053b731b7b07365b0b370b07365726072b052b3a0b210b073a3726172a072b052b271b3a0a3703270721071a5b073a072a05172a0a1207120b3a2a3726372a072327072507230))).map Grid.toRows)
private def box30328_27_gram102_run0 : Option (Grid 12) := box30328_27_gram102_run0Rows.map Grid.ofRows
private theorem box30328_27_gram102_run0_eq : (box30328_27_gram100_right.bind (run row30328Orientation.signs 32 0x8520827676856583807372638653538280528732637076206520321063b8827631768765658360737263865382538732637087306520612063b882b680b660738653653263b8865365b0637063b86072605265b0865072b5807387535320b210321053b731b7b07365b0b370b07365726072b052b3a0b210b073a3726172a072b052b271b3a0a3703270721071a5b073a072a05172a0a1207120b3a2a3726372a072327072507230)) = box30328_27_gram102_run0 := by decide +kernel

private def box30328_27_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram102_run0.bind (run row30328Orientation.signs 32 0x8520827676856583807372638653538280528732637076206520321063b8827631768765658360737263865382538732637087306520612063b882b680b660738653653263b8865365b0637063b86072605265b0865072b5807387535320b210321053b731b7b073))).map Grid.toRows)
private def box30328_27_gram102_run32 : Option (Grid 12) := box30328_27_gram102_run32Rows.map Grid.ofRows
private theorem box30328_27_gram102_run32_eq : (box30328_27_gram102_run0.bind (run row30328Orientation.signs 32 0x8520827676856583807372638653538280528732637076206520321063b8827631768765658360737263865382538732637087306520612063b882b680b660738653653263b8865365b0637063b86072605265b0865072b5807387535320b210321053b731b7b073)) = box30328_27_gram102_run32 := by decide +kernel

private def box30328_27_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram102_run32.bind (run row30328Orientation.signs 20 0x8520827676856583807372638653538280528732637076206520321063b882763176876565836073))).map Grid.toRows)
private def box30328_27_gram102_run64 : Option (Grid 12) := box30328_27_gram102_run64Rows.map Grid.ofRows
private theorem box30328_27_gram102_run64_eq : (box30328_27_gram102_run32.bind (run row30328Orientation.signs 20 0x8520827676856583807372638653538280528732637076206520321063b882763176876565836073)) = box30328_27_gram102_run64 := by decide +kernel

private theorem box30328_27_gram102_run : box30328_27_gram100_right.bind (run row30328Orientation.signs 84 0x8520827676856583807372638653538280528732637076206520321063b8827631768765658360737263865382538732637087306520612063b882b680b660738653653263b8865365b0637063b86072605265b0865072b5807387535320b210321053b731b7b07365b0b370b07365726072b052b3a0b210b073a3726172a072b052b271b3a0a3703270721071a5b073a072a05172a0a1207120b3a2a3726372a072327072507230) = box30328_27_gram102_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x8520827676856583807372638653538280528732637076206520321063b8827631768765658360737263865382538732637087306520612063b882b680b660738653653263b8865365b0637063b86072605265b0865072b5807387535320b210321053b731b7b07365b0b370b07365726072b052b3a0b210b073a3726172a072b052b271b3a0a3703270721071a5b073a072a05172a0a1207120b3a2a3726372a072327072507230 box30328_27_gram102_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x8520827676856583807372638653538280528732637076206520321063b8827631768765658360737263865382538732637087306520612063b882b680b660738653653263b8865365b0637063b86072605265b0865072b5807387535320b210321053b731b7b073 box30328_27_gram102_run32_eq (box30328_27_gram102_run64_eq))

def box30328_27_gram102 : Tree 12 := .close 84 0x8520827676856583807372638653538280528732637076206520321063b8827631768765658360737263865382538732637087306520612063b882b680b660738653653263b8865365b0637063b86072605265b0865072b5807387535320b210321053b731b7b07365b0b370b07365726072b052b3a0b210b073a3726172a072b052b271b3a0a3703270721071a5b073a072a05172a0a1207120b3a2a3726372a072327072507230
private theorem box30328_27_gram102_checked : box30328_27_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram100_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram102_run (by decide +kernel)

def box30328_27_gram100 : Tree 12 := .split 4 0xb0524251a0512150 0 7 (107299416468302) box30328_27_gram101 box30328_27_gram102
private theorem box30328_27_gram100_checked : box30328_27_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram96_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram100_run box30328_27_gram100_left_eq box30328_27_gram100_right_eq box30328_27_gram101_checked box30328_27_gram102_checked

def box30328_27_gram96 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (107299416468302) box30328_27_gram97 box30328_27_gram100
theorem box30328_27_gram96_checked : box30328_27_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram72_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram96_run box30328_27_gram96_left_eq box30328_27_gram96_right_eq box30328_27_gram97_checked box30328_27_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

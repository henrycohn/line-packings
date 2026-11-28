module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram88_left.bind (run row30328Orientation.signs 6 0xa051a172b052b27171207210))).map Grid.toRows)
private def box30328_31_gram89_run0 : Option (Grid 12) := box30328_31_gram89_run0Rows.map Grid.ofRows
private theorem box30328_31_gram89_run0_eq : (box30328_31_gram88_left.bind (run row30328Orientation.signs 6 0xa051a172b052b27171207210)) = box30328_31_gram89_run0 := by decide +kernel

private theorem box30328_31_gram89_run : box30328_31_gram88_left.bind (run row30328Orientation.signs 6 0xa051a172b052b27171207210) = box30328_31_gram89_run0 :=
  box30328_31_gram89_run0_eq

private def box30328_31_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram89_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram89_left : Option (Grid 12) := box30328_31_gram89_leftRows.map Grid.ofRows
private theorem box30328_31_gram89_left_eq : splitChild? row30328Orientation.signs box30328_31_gram89_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram89_left := by decide +kernel

private def box30328_31_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram89_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram89_right : Option (Grid 12) := box30328_31_gram89_rightRows.map Grid.ofRows
private theorem box30328_31_gram89_right_eq : splitChild? row30328Orientation.signs box30328_31_gram89_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram89_right := by decide +kernel

private def box30328_31_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram89_left.bind (run row30328Orientation.signs 32 0x82b686538253653263b882b6865363b843b88653b41086baa853a37263724031321043b853b7b370317031b765b0b3a0b250a372a072607274b1b071327071207210a8b572b571a5ba75))).map Grid.toRows)
private def box30328_31_gram90_run0 : Option (Grid 12) := box30328_31_gram90_run0Rows.map Grid.ofRows
private theorem box30328_31_gram90_run0_eq : (box30328_31_gram89_left.bind (run row30328Orientation.signs 32 0x82b686538253653263b882b6865363b843b88653b41086baa853a37263724031321043b853b7b370317031b765b0b3a0b250a372a072607274b1b071327071207210a8b572b571a5ba75)) = box30328_31_gram90_run0 := by decide +kernel

private def box30328_31_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram90_run0.bind (run row30328Orientation.signs 5 0x82b686538253653263b8))).map Grid.toRows)
private def box30328_31_gram90_run32 : Option (Grid 12) := box30328_31_gram90_run32Rows.map Grid.ofRows
private theorem box30328_31_gram90_run32_eq : (box30328_31_gram90_run0.bind (run row30328Orientation.signs 5 0x82b686538253653263b8)) = box30328_31_gram90_run32 := by decide +kernel

private theorem box30328_31_gram90_run : box30328_31_gram89_left.bind (run row30328Orientation.signs 37 0x82b686538253653263b882b6865363b843b88653b41086baa853a37263724031321043b853b7b370317031b765b0b3a0b250a372a072607274b1b071327071207210a8b572b571a5ba75) = box30328_31_gram90_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x82b686538253653263b882b6865363b843b88653b41086baa853a37263724031321043b853b7b370317031b765b0b3a0b250a372a072607274b1b071327071207210a8b572b571a5ba75 box30328_31_gram90_run0_eq (box30328_31_gram90_run32_eq)

private def box30328_31_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram90_run32 0 0 0 5 (114460207341168) false).map Grid.toRows)
private def box30328_31_gram90_left : Option (Grid 12) := box30328_31_gram90_leftRows.map Grid.ofRows
private theorem box30328_31_gram90_left_eq : splitChild? row30328Orientation.signs box30328_31_gram90_run32 0 0 0 5 (114460207341168) false = box30328_31_gram90_left := by decide +kernel

private def box30328_31_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram90_run32 0 0 0 5 (114460207341168) true).map Grid.toRows)
private def box30328_31_gram90_right : Option (Grid 12) := box30328_31_gram90_rightRows.map Grid.ofRows
private theorem box30328_31_gram90_right_eq : splitChild? row30328Orientation.signs box30328_31_gram90_run32 0 0 0 5 (114460207341168) true = box30328_31_gram90_right := by decide +kernel

private def box30328_31_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram90_left.bind (run row30328Orientation.signs 32 0xa64343a2a342a432643243616341423164a963b8426343a24382a6728672a372637261728732a432427164a963b882b6a2538253748243828672a3728732a4327432427164314231a6b0532031207210321082b67483825343828672a3726172a072607287324271b0714231712031207210321082b6748382538672b0528732a05121505320))).map Grid.toRows)
private def box30328_31_gram91_run0 : Option (Grid 12) := box30328_31_gram91_run0Rows.map Grid.ofRows
private theorem box30328_31_gram91_run0_eq : (box30328_31_gram90_left.bind (run row30328Orientation.signs 32 0xa64343a2a342a432643243616341423164a963b8426343a24382a6728672a372637261728732a432427164a963b882b6a2538253748243828672a3728732a4327432427164314231a6b0532031207210321082b67483825343828672a3726172a072607287324271b0714231712031207210321082b6748382538672b0528732a05121505320)) = box30328_31_gram91_run0 := by decide +kernel

private def box30328_31_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram91_run0.bind (run row30328Orientation.signs 32 0xa64343a2a342a432643243616341423164a963b8426343a24382a6728672a372637261728732a432427164a963b882b6a2538253748243828672a3728732a432743242716431))).map Grid.toRows)
private def box30328_31_gram91_run32 : Option (Grid 12) := box30328_31_gram91_run32Rows.map Grid.ofRows
private theorem box30328_31_gram91_run32_eq : (box30328_31_gram91_run0.bind (run row30328Orientation.signs 32 0xa64343a2a342a432643243616341423164a963b8426343a24382a6728672a372637261728732a432427164a963b882b6a2538253748243828672a3728732a432743242716431)) = box30328_31_gram91_run32 := by decide +kernel

private def box30328_31_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram91_run32.bind (run row30328Orientation.signs 3 0xa64343a2a342))).map Grid.toRows)
private def box30328_31_gram91_run64 : Option (Grid 12) := box30328_31_gram91_run64Rows.map Grid.ofRows
private theorem box30328_31_gram91_run64_eq : (box30328_31_gram91_run32.bind (run row30328Orientation.signs 3 0xa64343a2a342)) = box30328_31_gram91_run64 := by decide +kernel

private theorem box30328_31_gram91_run : box30328_31_gram90_left.bind (run row30328Orientation.signs 67 0xa64343a2a342a432643243616341423164a963b8426343a24382a6728672a372637261728732a432427164a963b882b6a2538253748243828672a3728732a4327432427164314231a6b0532031207210321082b67483825343828672a3726172a072607287324271b0714231712031207210321082b6748382538672b0528732a05121505320) = box30328_31_gram91_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0xa64343a2a342a432643243616341423164a963b8426343a24382a6728672a372637261728732a432427164a963b882b6a2538253748243828672a3728732a4327432427164314231a6b0532031207210321082b67483825343828672a3726172a072607287324271b0714231712031207210321082b6748382538672b0528732a05121505320 box30328_31_gram91_run0_eq (run_from_eq row30328Orientation.signs 32 3 0xa64343a2a342a432643243616341423164a963b8426343a24382a6728672a372637261728732a432427164a963b882b6a2538253748243828672a3728732a432743242716431 box30328_31_gram91_run32_eq (box30328_31_gram91_run64_eq))

def box30328_31_gram91 : Tree 12 := .close 67 0xa64343a2a342a432643243616341423164a963b8426343a24382a6728672a372637261728732a432427164a963b882b6a2538253748243828672a3728732a4327432427164314231a6b0532031207210321082b67483825343828672a3726172a072607287324271b0714231712031207210321082b6748382538672b0528732a05121505320
private theorem box30328_31_gram91_checked : box30328_31_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram90_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram91_run (by decide +kernel)

private def box30328_31_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram90_right.bind (run row30328Orientation.signs 32 0x64324361634164a942a34263a432436164a963b84382a4326471427182b6748243828672873274324271423182b674834382867287324231a6b043b882b682538672a37263726172607287324271b071b37071203120b4107210321082b674838672b0528732a0512150))).map Grid.toRows)
private def box30328_31_gram92_run0 : Option (Grid 12) := box30328_31_gram92_run0Rows.map Grid.ofRows
private theorem box30328_31_gram92_run0_eq : (box30328_31_gram90_right.bind (run row30328Orientation.signs 32 0x64324361634164a942a34263a432436164a963b84382a4326471427182b6748243828672873274324271423182b674834382867287324231a6b043b882b682538672a37263726172607287324271b071b37071203120b4107210321082b674838672b0528732a0512150)) = box30328_31_gram92_run0 := by decide +kernel

private def box30328_31_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram92_run0.bind (run row30328Orientation.signs 21 0x64324361634164a942a34263a432436164a963b84382a4326471427182b6748243828672873274324271))).map Grid.toRows)
private def box30328_31_gram92_run32 : Option (Grid 12) := box30328_31_gram92_run32Rows.map Grid.ofRows
private theorem box30328_31_gram92_run32_eq : (box30328_31_gram92_run0.bind (run row30328Orientation.signs 21 0x64324361634164a942a34263a432436164a963b84382a4326471427182b6748243828672873274324271)) = box30328_31_gram92_run32 := by decide +kernel

private theorem box30328_31_gram92_run : box30328_31_gram90_right.bind (run row30328Orientation.signs 53 0x64324361634164a942a34263a432436164a963b84382a4326471427182b6748243828672873274324271423182b674834382867287324231a6b043b882b682538672a37263726172607287324271b071b37071203120b4107210321082b674838672b0528732a0512150) = box30328_31_gram92_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x64324361634164a942a34263a432436164a963b84382a4326471427182b6748243828672873274324271423182b674834382867287324231a6b043b882b682538672a37263726172607287324271b071b37071203120b4107210321082b674838672b0528732a0512150 box30328_31_gram92_run0_eq (box30328_31_gram92_run32_eq)

def box30328_31_gram92 : Tree 12 := .close 53 0x64324361634164a942a34263a432436164a963b84382a4326471427182b6748243828672873274324271423182b674834382867287324231a6b043b882b682538672a37263726172607287324271b071b37071203120b4107210321082b674838672b0528732a0512150
private theorem box30328_31_gram92_checked : box30328_31_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram90_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram92_run (by decide +kernel)

def box30328_31_gram90 : Tree 12 := .split 37 0x82b686538253653263b882b6865363b843b88653b41086baa853a37263724031321043b853b7b370317031b765b0b3a0b250a372a072607274b1b071327071207210a8b572b571a5ba75 0 5 (114460207341168) box30328_31_gram91 box30328_31_gram92
private theorem box30328_31_gram90_checked : box30328_31_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram89_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram90_run box30328_31_gram90_left_eq box30328_31_gram90_right_eq box30328_31_gram91_checked box30328_31_gram92_checked

private def box30328_31_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram89_right.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075))).map Grid.toRows)
private def box30328_31_gram93_run0 : Option (Grid 12) := box30328_31_gram93_run0Rows.map Grid.ofRows
private theorem box30328_31_gram93_run0_eq : (box30328_31_gram89_right.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075)) = box30328_31_gram93_run0 := by decide +kernel

private theorem box30328_31_gram93_run : box30328_31_gram89_right.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075) = box30328_31_gram93_run0 :=
  box30328_31_gram93_run0_eq

def box30328_31_gram93 : Tree 12 := .close 4 0xb0a7ba75b075a075
private theorem box30328_31_gram93_checked : box30328_31_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram89_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram93_run (by decide +kernel)

def box30328_31_gram89 : Tree 12 := .split 6 0xa051a172b052b27171207210 5 7 (-199853574764677) box30328_31_gram90 box30328_31_gram93
theorem box30328_31_gram89_checked : box30328_31_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram88_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram89_run box30328_31_gram89_left_eq box30328_31_gram89_right_eq box30328_31_gram90_checked box30328_31_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

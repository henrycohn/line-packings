module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram10_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_19_gram30_run0 : Option (Grid 12) := box30328_19_gram30_run0Rows.map Grid.ofRows
private theorem box30328_19_gram30_run0_eq : (box30328_19_gram10_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_19_gram30_run0 := by decide +kernel

private theorem box30328_19_gram30_run : box30328_19_gram10_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_19_gram30_run0 :=
  box30328_19_gram30_run0_eq

private def box30328_19_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram30_run0 0 0 0 7 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram30_left : Option (Grid 12) := box30328_19_gram30_leftRows.map Grid.ofRows
private theorem box30328_19_gram30_left_eq : splitChild? row30328Orientation.signs box30328_19_gram30_run0 0 0 0 7 (92719166090920) false = box30328_19_gram30_left := by decide +kernel

private def box30328_19_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram30_run0 0 0 0 7 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram30_right : Option (Grid 12) := box30328_19_gram30_rightRows.map Grid.ofRows
private theorem box30328_19_gram30_right_eq : splitChild? row30328Orientation.signs box30328_19_gram30_run0 0 0 0 7 (92719166090920) true = box30328_19_gram30_right := by decide +kernel

private theorem box30328_19_gram31_run : box30328_19_gram30_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram30_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram30_left

private def box30328_19_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram30_left 0 0 5 7 (-186226320703543) false).map Grid.toRows)
private def box30328_19_gram31_left : Option (Grid 12) := box30328_19_gram31_leftRows.map Grid.ofRows
private theorem box30328_19_gram31_left_eq : splitChild? row30328Orientation.signs box30328_19_gram30_left 0 0 5 7 (-186226320703543) false = box30328_19_gram31_left := by decide +kernel

private def box30328_19_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram30_left 0 0 5 7 (-186226320703543) true).map Grid.toRows)
private def box30328_19_gram31_right : Option (Grid 12) := box30328_19_gram31_rightRows.map Grid.ofRows
private theorem box30328_19_gram31_right_eq : splitChild? row30328Orientation.signs box30328_19_gram30_left 0 0 5 7 (-186226320703543) true = box30328_19_gram31_right := by decide +kernel

private def box30328_19_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram31_left.bind (run row30328Orientation.signs 32 0x43b8b370b3a0a372321053b731b7a8b5b3a072b5a372a0726072b05274b1b271b07132707120721072b571a5b073b271a051b3a0a1207120721071a5b073b3a2a372a0723270a120721071a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram32_run0 : Option (Grid 12) := box30328_19_gram32_run0Rows.map Grid.ofRows
private theorem box30328_19_gram32_run0_eq : (box30328_19_gram31_left.bind (run row30328Orientation.signs 32 0x43b8b370b3a0a372321053b731b7a8b5b3a072b5a372a0726072b05274b1b271b07132707120721072b571a5b073b271a051b3a0a1207120721071a5b073b3a2a372a0723270a120721071a5a072b052a05172b5a1b5b2a5ba75)) = box30328_19_gram32_run0 := by decide +kernel

private def box30328_19_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram32_run0.bind (run row30328Orientation.signs 13 0x43b8b370b3a0a372321053b731b7a8b5b3a072b5a372a0726072))).map Grid.toRows)
private def box30328_19_gram32_run32 : Option (Grid 12) := box30328_19_gram32_run32Rows.map Grid.ofRows
private theorem box30328_19_gram32_run32_eq : (box30328_19_gram32_run0.bind (run row30328Orientation.signs 13 0x43b8b370b3a0a372321053b731b7a8b5b3a072b5a372a0726072)) = box30328_19_gram32_run32 := by decide +kernel

private theorem box30328_19_gram32_run : box30328_19_gram31_left.bind (run row30328Orientation.signs 45 0x43b8b370b3a0a372321053b731b7a8b5b3a072b5a372a0726072b05274b1b271b07132707120721072b571a5b073b271a051b3a0a1207120721071a5b073b3a2a372a0723270a120721071a5a072b052a05172b5a1b5b2a5ba75) = box30328_19_gram32_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x43b8b370b3a0a372321053b731b7a8b5b3a072b5a372a0726072b05274b1b271b07132707120721072b571a5b073b271a051b3a0a1207120721071a5b073b3a2a372a0723270a120721071a5a072b052a05172b5a1b5b2a5ba75 box30328_19_gram32_run0_eq (box30328_19_gram32_run32_eq)

private def box30328_19_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram32_run32 0 0 0 5 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram32_left : Option (Grid 12) := box30328_19_gram32_leftRows.map Grid.ofRows
private theorem box30328_19_gram32_left_eq : splitChild? row30328Orientation.signs box30328_19_gram32_run32 0 0 0 5 (104195473702612) false = box30328_19_gram32_left := by decide +kernel

private def box30328_19_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram32_run32 0 0 0 5 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram32_right : Option (Grid 12) := box30328_19_gram32_rightRows.map Grid.ofRows
private theorem box30328_19_gram32_right_eq : splitChild? row30328Orientation.signs box30328_19_gram32_run32 0 0 0 5 (104195473702612) true = box30328_19_gram32_right := by decide +kernel

private def box30328_19_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram32_left.bind (run row30328Orientation.signs 32 0x74a2a47242717461746064a97483875343a2a3726172607260528732a6326532a432427164314231403153203120741072104210321063b843b882b68653a253a3726372403165b0b370b250532071203120721032106172b052315021505320))).map Grid.toRows)
private def box30328_19_gram33_run0 : Option (Grid 12) := box30328_19_gram33_run0Rows.map Grid.ofRows
private theorem box30328_19_gram33_run0_eq : (box30328_19_gram32_left.bind (run row30328Orientation.signs 32 0x74a2a47242717461746064a97483875343a2a3726172607260528732a6326532a432427164314231403153203120741072104210321063b843b882b68653a253a3726372403165b0b370b250532071203120721032106172b052315021505320)) = box30328_19_gram33_run0 := by decide +kernel

private def box30328_19_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram33_run0.bind (run row30328Orientation.signs 16 0x74a2a47242717461746064a97483875343a2a3726172607260528732a6326532))).map Grid.toRows)
private def box30328_19_gram33_run32 : Option (Grid 12) := box30328_19_gram33_run32Rows.map Grid.ofRows
private theorem box30328_19_gram33_run32_eq : (box30328_19_gram33_run0.bind (run row30328Orientation.signs 16 0x74a2a47242717461746064a97483875343a2a3726172607260528732a6326532)) = box30328_19_gram33_run32 := by decide +kernel

private theorem box30328_19_gram33_run : box30328_19_gram32_left.bind (run row30328Orientation.signs 48 0x74a2a47242717461746064a97483875343a2a3726172607260528732a6326532a432427164314231403153203120741072104210321063b843b882b68653a253a3726372403165b0b370b250532071203120721032106172b052315021505320) = box30328_19_gram33_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x74a2a47242717461746064a97483875343a2a3726172607260528732a6326532a432427164314231403153203120741072104210321063b843b882b68653a253a3726372403165b0b370b250532071203120721032106172b052315021505320 box30328_19_gram33_run0_eq (box30328_19_gram33_run32_eq)

def box30328_19_gram33 : Tree 12 := .close 48 0x74a2a47242717461746064a97483875343a2a3726172607260528732a6326532a432427164314231403153203120741072104210321063b843b882b68653a253a3726372403165b0b370b250532071203120721032106172b052315021505320
private theorem box30328_19_gram33_checked : box30328_19_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram32_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram33_run (by decide +kernel)

private def box30328_19_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram32_right.bind (run row30328Orientation.signs 32 0xa64343a2a672a4326432427143614231748064a963b88765748372638653a253a4825382438261728052a8328732a6326532a432427163b88276748386538253a3728732653263b882b687a3865386baa853a253a3726372423165b05320421032104031a6b0ba703170b25043b831b76072b071b370712031207210b0522150))).map Grid.toRows)
private def box30328_19_gram34_run0 : Option (Grid 12) := box30328_19_gram34_run0Rows.map Grid.ofRows
private theorem box30328_19_gram34_run0_eq : (box30328_19_gram32_right.bind (run row30328Orientation.signs 32 0xa64343a2a672a4326432427143614231748064a963b88765748372638653a253a4825382438261728052a8328732a6326532a432427163b88276748386538253a3728732653263b882b687a3865386baa853a253a3726372423165b05320421032104031a6b0ba703170b25043b831b76072b071b370712031207210b0522150)) = box30328_19_gram34_run0 := by decide +kernel

private def box30328_19_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram34_run0.bind (run row30328Orientation.signs 32 0xa64343a2a672a4326432427143614231748064a963b88765748372638653a253a4825382438261728052a8328732a6326532a432427163b88276748386538253))).map Grid.toRows)
private def box30328_19_gram34_run32 : Option (Grid 12) := box30328_19_gram34_run32Rows.map Grid.ofRows
private theorem box30328_19_gram34_run32_eq : (box30328_19_gram34_run0.bind (run row30328Orientation.signs 32 0xa64343a2a672a4326432427143614231748064a963b88765748372638653a253a4825382438261728052a8328732a6326532a432427163b88276748386538253)) = box30328_19_gram34_run32 := by decide +kernel

private theorem box30328_19_gram34_run : box30328_19_gram32_right.bind (run row30328Orientation.signs 64 0xa64343a2a672a4326432427143614231748064a963b88765748372638653a253a4825382438261728052a8328732a6326532a432427163b88276748386538253a3728732653263b882b687a3865386baa853a253a3726372423165b05320421032104031a6b0ba703170b25043b831b76072b071b370712031207210b0522150) = box30328_19_gram34_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0xa64343a2a672a4326432427143614231748064a963b88765748372638653a253a4825382438261728052a8328732a6326532a432427163b88276748386538253a3728732653263b882b687a3865386baa853a253a3726372423165b05320421032104031a6b0ba703170b25043b831b76072b071b370712031207210b0522150 box30328_19_gram34_run0_eq (box30328_19_gram34_run32_eq)

def box30328_19_gram34 : Tree 12 := .close 64 0xa64343a2a672a4326432427143614231748064a963b88765748372638653a253a4825382438261728052a8328732a6326532a432427163b88276748386538253a3728732653263b882b687a3865386baa853a253a3726372423165b05320421032104031a6b0ba703170b25043b831b76072b071b370712031207210b0522150
private theorem box30328_19_gram34_checked : box30328_19_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram32_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram34_run (by decide +kernel)

def box30328_19_gram32 : Tree 12 := .split 45 0x43b8b370b3a0a372321053b731b7a8b5b3a072b5a372a0726072b05274b1b271b07132707120721072b571a5b073b271a051b3a0a1207120721071a5b073b3a2a372a0723270a120721071a5a072b052a05172b5a1b5b2a5ba75 0 5 (104195473702612) box30328_19_gram33 box30328_19_gram34
private theorem box30328_19_gram32_checked : box30328_19_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram31_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram32_run box30328_19_gram32_left_eq box30328_19_gram32_right_eq box30328_19_gram33_checked box30328_19_gram34_checked

private def box30328_19_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram31_right.bind (run row30328Orientation.signs 16 0xa075a0725072721072b571a5a172b271a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_19_gram35_run0 : Option (Grid 12) := box30328_19_gram35_run0Rows.map Grid.ofRows
private theorem box30328_19_gram35_run0_eq : (box30328_19_gram31_right.bind (run row30328Orientation.signs 16 0xa075a0725072721072b571a5a172b271a0517120721072b5a1b5b2a571a5ba75)) = box30328_19_gram35_run0 := by decide +kernel

private theorem box30328_19_gram35_run : box30328_19_gram31_right.bind (run row30328Orientation.signs 16 0xa075a0725072721072b571a5a172b271a0517120721072b5a1b5b2a571a5ba75) = box30328_19_gram35_run0 :=
  box30328_19_gram35_run0_eq

def box30328_19_gram35 : Tree 12 := .close 16 0xa075a0725072721072b571a5a172b271a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_19_gram35_checked : box30328_19_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram31_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram35_run (by decide +kernel)

def box30328_19_gram31 : Tree 12 := .split 0 0x0 5 7 (-186226320703543) box30328_19_gram32 box30328_19_gram35
private theorem box30328_19_gram31_checked : box30328_19_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram30_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram31_run box30328_19_gram31_left_eq box30328_19_gram31_right_eq box30328_19_gram32_checked box30328_19_gram35_checked

private def box30328_19_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram30_right.bind (run row30328Orientation.signs 3 0x712080737230))).map Grid.toRows)
private def box30328_19_gram36_run0 : Option (Grid 12) := box30328_19_gram36_run0Rows.map Grid.ofRows
private theorem box30328_19_gram36_run0_eq : (box30328_19_gram30_right.bind (run row30328Orientation.signs 3 0x712080737230)) = box30328_19_gram36_run0 := by decide +kernel

private theorem box30328_19_gram36_run : box30328_19_gram30_right.bind (run row30328Orientation.signs 3 0x712080737230) = box30328_19_gram36_run0 :=
  box30328_19_gram36_run0_eq

private def box30328_19_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram36_run0 0 0 5 7 (-186226320703543) false).map Grid.toRows)
private def box30328_19_gram36_left : Option (Grid 12) := box30328_19_gram36_leftRows.map Grid.ofRows
private theorem box30328_19_gram36_left_eq : splitChild? row30328Orientation.signs box30328_19_gram36_run0 0 0 5 7 (-186226320703543) false = box30328_19_gram36_left := by decide +kernel

private def box30328_19_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram36_run0 0 0 5 7 (-186226320703543) true).map Grid.toRows)
private def box30328_19_gram36_right : Option (Grid 12) := box30328_19_gram36_rightRows.map Grid.ofRows
private theorem box30328_19_gram36_right_eq : splitChild? row30328Orientation.signs box30328_19_gram36_run0 0 0 5 7 (-186226320703543) true = box30328_19_gram36_right := by decide +kernel

private def box30328_19_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram36_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram37_run0 : Option (Grid 12) := box30328_19_gram37_run0Rows.map Grid.ofRows
private theorem box30328_19_gram37_run0_eq : (box30328_19_gram36_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_19_gram37_run0 := by decide +kernel

private theorem box30328_19_gram37_run : box30328_19_gram36_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_19_gram37_run0 :=
  box30328_19_gram37_run0_eq

private def box30328_19_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram37_run0 0 0 0 5 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram37_left : Option (Grid 12) := box30328_19_gram37_leftRows.map Grid.ofRows
private theorem box30328_19_gram37_left_eq : splitChild? row30328Orientation.signs box30328_19_gram37_run0 0 0 0 5 (104195473702612) false = box30328_19_gram37_left := by decide +kernel

private def box30328_19_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram37_run0 0 0 0 5 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram37_right : Option (Grid 12) := box30328_19_gram37_rightRows.map Grid.ofRows
private theorem box30328_19_gram37_right_eq : splitChild? row30328Orientation.signs box30328_19_gram37_run0 0 0 0 5 (104195473702612) true = box30328_19_gram37_right := by decide +kernel

private def box30328_19_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram37_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150))).map Grid.toRows)
private def box30328_19_gram38_run0 : Option (Grid 12) := box30328_19_gram38_run0Rows.map Grid.ofRows
private theorem box30328_19_gram38_run0_eq : (box30328_19_gram37_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150)) = box30328_19_gram38_run0 := by decide +kernel

private theorem box30328_19_gram38_run : box30328_19_gram37_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150) = box30328_19_gram38_run0 :=
  box30328_19_gram38_run0_eq

private def box30328_19_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram38_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram38_left : Option (Grid 12) := box30328_19_gram38_leftRows.map Grid.ofRows
private theorem box30328_19_gram38_left_eq : splitChild? row30328Orientation.signs box30328_19_gram38_run0 0 0 0 7 (104195473702612) false = box30328_19_gram38_left := by decide +kernel

private def box30328_19_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram38_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram38_right : Option (Grid 12) := box30328_19_gram38_rightRows.map Grid.ofRows
private theorem box30328_19_gram38_right_eq : splitChild? row30328Orientation.signs box30328_19_gram38_run0 0 0 0 7 (104195473702612) true = box30328_19_gram38_right := by decide +kernel

private def box30328_19_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram38_left.bind (run row30328Orientation.signs 32 0x643242717461436163416431423164a963b874837263865343a24382a37261728732a63276326532a4324271423171303120741063b882b68653a2538253a3726372403165b08230713063205320321043b853b76072605265b0b37031703120b2107210321031b7b07374b1b3a071a5b073b3a2a372a172a0726072327071207210))).map Grid.toRows)
private def box30328_19_gram39_run0 : Option (Grid 12) := box30328_19_gram39_run0Rows.map Grid.ofRows
private theorem box30328_19_gram39_run0_eq : (box30328_19_gram38_left.bind (run row30328Orientation.signs 32 0x643242717461436163416431423164a963b874837263865343a24382a37261728732a63276326532a4324271423171303120741063b882b68653a2538253a3726372403165b08230713063205320321043b853b76072605265b0b37031703120b2107210321031b7b07374b1b3a071a5b073b3a2a372a172a0726072327071207210)) = box30328_19_gram39_run0 := by decide +kernel

private def box30328_19_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram39_run0.bind (run row30328Orientation.signs 32 0x643242717461436163416431423164a963b874837263865343a24382a37261728732a63276326532a4324271423171303120741063b882b68653a2538253a3726372))).map Grid.toRows)
private def box30328_19_gram39_run32 : Option (Grid 12) := box30328_19_gram39_run32Rows.map Grid.ofRows
private theorem box30328_19_gram39_run32_eq : (box30328_19_gram39_run0.bind (run row30328Orientation.signs 32 0x643242717461436163416431423164a963b874837263865343a24382a37261728732a63276326532a4324271423171303120741063b882b68653a2538253a3726372)) = box30328_19_gram39_run32 := by decide +kernel

private def box30328_19_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram39_run32.bind (run row30328Orientation.signs 1 0x6432))).map Grid.toRows)
private def box30328_19_gram39_run64 : Option (Grid 12) := box30328_19_gram39_run64Rows.map Grid.ofRows
private theorem box30328_19_gram39_run64_eq : (box30328_19_gram39_run32.bind (run row30328Orientation.signs 1 0x6432)) = box30328_19_gram39_run64 := by decide +kernel

private theorem box30328_19_gram39_run : box30328_19_gram38_left.bind (run row30328Orientation.signs 65 0x643242717461436163416431423164a963b874837263865343a24382a37261728732a63276326532a4324271423171303120741063b882b68653a2538253a3726372403165b08230713063205320321043b853b76072605265b0b37031703120b2107210321031b7b07374b1b3a071a5b073b3a2a372a172a0726072327071207210) = box30328_19_gram39_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x643242717461436163416431423164a963b874837263865343a24382a37261728732a63276326532a4324271423171303120741063b882b68653a2538253a3726372403165b08230713063205320321043b853b76072605265b0b37031703120b2107210321031b7b07374b1b3a071a5b073b3a2a372a172a0726072327071207210 box30328_19_gram39_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x643242717461436163416431423164a963b874837263865343a24382a37261728732a63276326532a4324271423171303120741063b882b68653a2538253a3726372 box30328_19_gram39_run32_eq (box30328_19_gram39_run64_eq))

def box30328_19_gram39 : Tree 12 := .close 65 0x643242717461436163416431423164a963b874837263865343a24382a37261728732a63276326532a4324271423171303120741063b882b68653a2538253a3726372403165b08230713063205320321043b853b76072605265b0b37031703120b2107210321031b7b07374b1b3a071a5b073b3a2a372a172a0726072327071207210
private theorem box30328_19_gram39_checked : box30328_19_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram38_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram39_run (by decide +kernel)

private def box30328_19_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram38_right.bind (run row30328Orientation.signs 32 0x532032868276327672b56385b265658385638653825363728732763265325320321063b882b672b586536372635265b08650b250315053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b0738073b3a26572a372a07232707230))).map Grid.toRows)
private def box30328_19_gram40_run0 : Option (Grid 12) := box30328_19_gram40_run0Rows.map Grid.ofRows
private theorem box30328_19_gram40_run0_eq : (box30328_19_gram38_right.bind (run row30328Orientation.signs 32 0x532032868276327672b56385b265658385638653825363728732763265325320321063b882b672b586536372635265b08650b250315053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b0738073b3a26572a372a07232707230)) = box30328_19_gram40_run0 := by decide +kernel

private def box30328_19_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram40_run0.bind (run row30328Orientation.signs 20 0x532032868276327672b56385b265658385638653825363728732763265325320321063b882b672b5))).map Grid.toRows)
private def box30328_19_gram40_run32 : Option (Grid 12) := box30328_19_gram40_run32Rows.map Grid.ofRows
private theorem box30328_19_gram40_run32_eq : (box30328_19_gram40_run0.bind (run row30328Orientation.signs 20 0x532032868276327672b56385b265658385638653825363728732763265325320321063b882b672b5)) = box30328_19_gram40_run32 := by decide +kernel

private theorem box30328_19_gram40_run : box30328_19_gram38_right.bind (run row30328Orientation.signs 52 0x532032868276327672b56385b265658385638653825363728732763265325320321063b882b672b586536372635265b08650b250315053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b0738073b3a26572a372a07232707230) = box30328_19_gram40_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x532032868276327672b56385b265658385638653825363728732763265325320321063b882b672b586536372635265b08650b250315053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b0738073b3a26572a372a07232707230 box30328_19_gram40_run0_eq (box30328_19_gram40_run32_eq)

def box30328_19_gram40 : Tree 12 := .close 52 0x532032868276327672b56385b265658385638653825363728732763265325320321063b882b672b586536372635265b08650b250315053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b0738073b3a26572a372a07232707230
private theorem box30328_19_gram40_checked : box30328_19_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram38_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram40_run (by decide +kernel)

def box30328_19_gram38 : Tree 12 := .split 4 0xb0524251a0512150 0 7 (104195473702612) box30328_19_gram39 box30328_19_gram40
private theorem box30328_19_gram38_checked : box30328_19_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram37_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram38_run box30328_19_gram38_left_eq box30328_19_gram38_right_eq box30328_19_gram39_checked box30328_19_gram40_checked

private def box30328_19_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram37_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_19_gram41_run0 : Option (Grid 12) := box30328_19_gram41_run0Rows.map Grid.ofRows
private theorem box30328_19_gram41_run0_eq : (box30328_19_gram37_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_19_gram41_run0 := by decide +kernel

private theorem box30328_19_gram41_run : box30328_19_gram37_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_19_gram41_run0 :=
  box30328_19_gram41_run0_eq

private def box30328_19_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram41_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram41_left : Option (Grid 12) := box30328_19_gram41_leftRows.map Grid.ofRows
private theorem box30328_19_gram41_left_eq : splitChild? row30328Orientation.signs box30328_19_gram41_run0 0 0 0 7 (104195473702612) false = box30328_19_gram41_left := by decide +kernel

private def box30328_19_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram41_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram41_right : Option (Grid 12) := box30328_19_gram41_rightRows.map Grid.ofRows
private theorem box30328_19_gram41_right_eq : splitChild? row30328Orientation.signs box30328_19_gram41_run0 0 0 0 7 (104195473702612) true = box30328_19_gram41_right := by decide +kernel

private def box30328_19_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram41_left.bind (run row30328Orientation.signs 24 0xb25043b8b073607272a0b370b31031b7b073b052b271b3a0a37071a5b073b3a2a372a172a072b052b271327071207210))).map Grid.toRows)
private def box30328_19_gram42_run0 : Option (Grid 12) := box30328_19_gram42_run0Rows.map Grid.ofRows
private theorem box30328_19_gram42_run0_eq : (box30328_19_gram41_left.bind (run row30328Orientation.signs 24 0xb25043b8b073607272a0b370b31031b7b073b052b271b3a0a37071a5b073b3a2a372a172a072b052b271327071207210)) = box30328_19_gram42_run0 := by decide +kernel

private theorem box30328_19_gram42_run : box30328_19_gram41_left.bind (run row30328Orientation.signs 24 0xb25043b8b073607272a0b370b31031b7b073b052b271b3a0a37071a5b073b3a2a372a172a072b052b271327071207210) = box30328_19_gram42_run0 :=
  box30328_19_gram42_run0_eq

private def box30328_19_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram42_run0 0 0 5 7 (-196854281455692) false).map Grid.toRows)
private def box30328_19_gram42_left : Option (Grid 12) := box30328_19_gram42_leftRows.map Grid.ofRows
private theorem box30328_19_gram42_left_eq : splitChild? row30328Orientation.signs box30328_19_gram42_run0 0 0 5 7 (-196854281455692) false = box30328_19_gram42_left := by decide +kernel

private def box30328_19_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram42_run0 0 0 5 7 (-196854281455692) true).map Grid.toRows)
private def box30328_19_gram42_right : Option (Grid 12) := box30328_19_gram42_rightRows.map Grid.ofRows
private theorem box30328_19_gram42_right_eq : splitChild? row30328Orientation.signs box30328_19_gram42_run0 0 0 5 7 (-196854281455692) true = box30328_19_gram42_right := by decide +kernel

private def box30328_19_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram42_left.bind (run row30328Orientation.signs 32 0xa4324271746143616431746064a963b843b8b486728674838653a48261526052a8328732a6326532a43242716431741064a963b882b665838653a2538253a37263726172a43242714231a6b065b082307130532074104210321086baa853a372a072607274b14031a6b03170321053b731b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_19_gram43_run0 : Option (Grid 12) := box30328_19_gram43_run0Rows.map Grid.ofRows
private theorem box30328_19_gram43_run0_eq : (box30328_19_gram42_left.bind (run row30328Orientation.signs 32 0xa4324271746143616431746064a963b843b8b486728674838653a48261526052a8328732a6326532a43242716431741064a963b882b665838653a2538253a37263726172a43242714231a6b065b082307130532074104210321086baa853a372a072607274b14031a6b03170321053b731b7a8b572b571a5ba75)) = box30328_19_gram43_run0 := by decide +kernel

private def box30328_19_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram43_run0.bind (run row30328Orientation.signs 29 0xa4324271746143616431746064a963b843b8b486728674838653a48261526052a8328732a6326532a43242716431741064a963b882b665838653))).map Grid.toRows)
private def box30328_19_gram43_run32 : Option (Grid 12) := box30328_19_gram43_run32Rows.map Grid.ofRows
private theorem box30328_19_gram43_run32_eq : (box30328_19_gram43_run0.bind (run row30328Orientation.signs 29 0xa4324271746143616431746064a963b843b8b486728674838653a48261526052a8328732a6326532a43242716431741064a963b882b665838653)) = box30328_19_gram43_run32 := by decide +kernel

private theorem box30328_19_gram43_run : box30328_19_gram42_left.bind (run row30328Orientation.signs 61 0xa4324271746143616431746064a963b843b8b486728674838653a48261526052a8328732a6326532a43242716431741064a963b882b665838653a2538253a37263726172a43242714231a6b065b082307130532074104210321086baa853a372a072607274b14031a6b03170321053b731b7a8b572b571a5ba75) = box30328_19_gram43_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0xa4324271746143616431746064a963b843b8b486728674838653a48261526052a8328732a6326532a43242716431741064a963b882b665838653a2538253a37263726172a43242714231a6b065b082307130532074104210321086baa853a372a072607274b14031a6b03170321053b731b7a8b572b571a5ba75 box30328_19_gram43_run0_eq (box30328_19_gram43_run32_eq)

def box30328_19_gram43 : Tree 12 := .close 61 0xa4324271746143616431746064a963b843b8b486728674838653a48261526052a8328732a6326532a43242716431741064a963b882b665838653a2538253a37263726172a43242714231a6b065b082307130532074104210321086baa853a372a072607274b14031a6b03170321053b731b7a8b572b571a5ba75
private theorem box30328_19_gram43_checked : box30328_19_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram42_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram43_run (by decide +kernel)

private def box30328_19_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram42_right.bind (run row30328Orientation.signs 26 0x86528532653263b882b6b265658386538253637265b082305320321086baa853a372607231707210321053b731b7a8b572b571a5))).map Grid.toRows)
private def box30328_19_gram44_run0 : Option (Grid 12) := box30328_19_gram44_run0Rows.map Grid.ofRows
private theorem box30328_19_gram44_run0_eq : (box30328_19_gram42_right.bind (run row30328Orientation.signs 26 0x86528532653263b882b6b265658386538253637265b082305320321086baa853a372607231707210321053b731b7a8b572b571a5)) = box30328_19_gram44_run0 := by decide +kernel

private theorem box30328_19_gram44_run : box30328_19_gram42_right.bind (run row30328Orientation.signs 26 0x86528532653263b882b6b265658386538253637265b082305320321086baa853a372607231707210321053b731b7a8b572b571a5) = box30328_19_gram44_run0 :=
  box30328_19_gram44_run0_eq

def box30328_19_gram44 : Tree 12 := .close 26 0x86528532653263b882b6b265658386538253637265b082305320321086baa853a372607231707210321053b731b7a8b572b571a5
private theorem box30328_19_gram44_checked : box30328_19_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram42_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram44_run (by decide +kernel)

def box30328_19_gram42 : Tree 12 := .split 24 0xb25043b8b073607272a0b370b31031b7b073b052b271b3a0a37071a5b073b3a2a372a172a072b052b271327071207210 5 7 (-196854281455692) box30328_19_gram43 box30328_19_gram44
private theorem box30328_19_gram42_checked : box30328_19_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram41_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram42_run box30328_19_gram42_left_eq box30328_19_gram42_right_eq box30328_19_gram43_checked box30328_19_gram44_checked

private def box30328_19_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram41_right.bind (run row30328Orientation.signs 32 0x8073805285323210827631766385876565837263865382535382873263708250823065206120321063b880b6827631a5807360738653a372873287b08730321063b882b680b631a58653a372617265b063708650632053206072605265b0321053b731b772b571a5b0736072b052b3a072a0a1207120b210b0738073b3a26572a372a072327072507230))).map Grid.toRows)
private def box30328_19_gram45_run0 : Option (Grid 12) := box30328_19_gram45_run0Rows.map Grid.ofRows
private theorem box30328_19_gram45_run0_eq : (box30328_19_gram41_right.bind (run row30328Orientation.signs 32 0x8073805285323210827631766385876565837263865382535382873263708250823065206120321063b880b6827631a5807360738653a372873287b08730321063b882b680b631a58653a372617265b063708650632053206072605265b0321053b731b772b571a5b0736072b052b3a072a0a1207120b210b0738073b3a26572a372a072327072507230)) = box30328_19_gram45_run0 := by decide +kernel

private def box30328_19_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram45_run0.bind (run row30328Orientation.signs 32 0x8073805285323210827631766385876565837263865382535382873263708250823065206120321063b880b6827631a5807360738653a372873287b08730321063b882b680b631a58653))).map Grid.toRows)
private def box30328_19_gram45_run32 : Option (Grid 12) := box30328_19_gram45_run32Rows.map Grid.ofRows
private theorem box30328_19_gram45_run32_eq : (box30328_19_gram45_run0.bind (run row30328Orientation.signs 32 0x8073805285323210827631766385876565837263865382535382873263708250823065206120321063b880b6827631a5807360738653a372873287b08730321063b882b680b631a58653)) = box30328_19_gram45_run32 := by decide +kernel

private def box30328_19_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram45_run32.bind (run row30328Orientation.signs 5 0x80738052853232108276))).map Grid.toRows)
private def box30328_19_gram45_run64 : Option (Grid 12) := box30328_19_gram45_run64Rows.map Grid.ofRows
private theorem box30328_19_gram45_run64_eq : (box30328_19_gram45_run32.bind (run row30328Orientation.signs 5 0x80738052853232108276)) = box30328_19_gram45_run64 := by decide +kernel

private theorem box30328_19_gram45_run : box30328_19_gram41_right.bind (run row30328Orientation.signs 69 0x8073805285323210827631766385876565837263865382535382873263708250823065206120321063b880b6827631a5807360738653a372873287b08730321063b882b680b631a58653a372617265b063708650632053206072605265b0321053b731b772b571a5b0736072b052b3a072a0a1207120b210b0738073b3a26572a372a072327072507230) = box30328_19_gram45_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x8073805285323210827631766385876565837263865382535382873263708250823065206120321063b880b6827631a5807360738653a372873287b08730321063b882b680b631a58653a372617265b063708650632053206072605265b0321053b731b772b571a5b0736072b052b3a072a0a1207120b210b0738073b3a26572a372a072327072507230 box30328_19_gram45_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x8073805285323210827631766385876565837263865382535382873263708250823065206120321063b880b6827631a5807360738653a372873287b08730321063b882b680b631a58653 box30328_19_gram45_run32_eq (box30328_19_gram45_run64_eq))

def box30328_19_gram45 : Tree 12 := .close 69 0x8073805285323210827631766385876565837263865382535382873263708250823065206120321063b880b6827631a5807360738653a372873287b08730321063b882b680b631a58653a372617265b063708650632053206072605265b0321053b731b772b571a5b0736072b052b3a072a0a1207120b210b0738073b3a26572a372a072327072507230
private theorem box30328_19_gram45_checked : box30328_19_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram41_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram45_run (by decide +kernel)

def box30328_19_gram41 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (104195473702612) box30328_19_gram42 box30328_19_gram45
private theorem box30328_19_gram41_checked : box30328_19_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram37_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram41_run box30328_19_gram41_left_eq box30328_19_gram41_right_eq box30328_19_gram42_checked box30328_19_gram45_checked

def box30328_19_gram37 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (104195473702612) box30328_19_gram38 box30328_19_gram41
private theorem box30328_19_gram37_checked : box30328_19_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram36_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram37_run box30328_19_gram37_left_eq box30328_19_gram37_right_eq box30328_19_gram38_checked box30328_19_gram41_checked

private def box30328_19_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram36_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram46_run0 : Option (Grid 12) := box30328_19_gram46_run0Rows.map Grid.ofRows
private theorem box30328_19_gram46_run0_eq : (box30328_19_gram36_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_19_gram46_run0 := by decide +kernel

private theorem box30328_19_gram46_run : box30328_19_gram36_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_19_gram46_run0 :=
  box30328_19_gram46_run0_eq

private def box30328_19_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram46_run0 0 0 0 5 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram46_left : Option (Grid 12) := box30328_19_gram46_leftRows.map Grid.ofRows
private theorem box30328_19_gram46_left_eq : splitChild? row30328Orientation.signs box30328_19_gram46_run0 0 0 0 5 (104195473702612) false = box30328_19_gram46_left := by decide +kernel

private def box30328_19_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram46_run0 0 0 0 5 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram46_right : Option (Grid 12) := box30328_19_gram46_rightRows.map Grid.ofRows
private theorem box30328_19_gram46_right_eq : splitChild? row30328Orientation.signs box30328_19_gram46_run0 0 0 0 5 (104195473702612) true = box30328_19_gram46_right := by decide +kernel

private def box30328_19_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram46_left.bind (run row30328Orientation.signs 32 0x8265658385738273825372536372876286b0537086508230532072103210805365b03150713053203120321053b731b7b0736072b3a072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5a372a172a072b052b271a05132707120721072b571a5b073a172b27171207210b3a771a5a372a1727120721071a5a1723270712072102150))).map Grid.toRows)
private def box30328_19_gram47_run0 : Option (Grid 12) := box30328_19_gram47_run0Rows.map Grid.ofRows
private theorem box30328_19_gram47_run0_eq : (box30328_19_gram46_left.bind (run row30328Orientation.signs 32 0x8265658385738273825372536372876286b0537086508230532072103210805365b03150713053203120321053b731b7b0736072b3a072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5a372a172a072b052b271a05132707120721072b571a5b073a172b27171207210b3a771a5a372a1727120721071a5a1723270712072102150)) = box30328_19_gram47_run0 := by decide +kernel

private def box30328_19_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram47_run0.bind (run row30328Orientation.signs 32 0x8265658385738273825372536372876286b0537086508230532072103210805365b03150713053203120321053b731b7b0736072b3a072b571a5b073a372a172a072b052b271a051b3a032707120))).map Grid.toRows)
private def box30328_19_gram47_run32 : Option (Grid 12) := box30328_19_gram47_run32Rows.map Grid.ofRows
private theorem box30328_19_gram47_run32_eq : (box30328_19_gram47_run0.bind (run row30328Orientation.signs 32 0x8265658385738273825372536372876286b0537086508230532072103210805365b03150713053203120321053b731b7b0736072b3a072b571a5b073a372a172a072b052b271a051b3a032707120)) = box30328_19_gram47_run32 := by decide +kernel

private def box30328_19_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram47_run32.bind (run row30328Orientation.signs 7 0x8265658385738273825372536372))).map Grid.toRows)
private def box30328_19_gram47_run64 : Option (Grid 12) := box30328_19_gram47_run64Rows.map Grid.ofRows
private theorem box30328_19_gram47_run64_eq : (box30328_19_gram47_run32.bind (run row30328Orientation.signs 7 0x8265658385738273825372536372)) = box30328_19_gram47_run64 := by decide +kernel

private theorem box30328_19_gram47_run : box30328_19_gram46_left.bind (run row30328Orientation.signs 71 0x8265658385738273825372536372876286b0537086508230532072103210805365b03150713053203120321053b731b7b0736072b3a072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5a372a172a072b052b271a05132707120721072b571a5b073a172b27171207210b3a771a5a372a1727120721071a5a1723270712072102150) = box30328_19_gram47_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x8265658385738273825372536372876286b0537086508230532072103210805365b03150713053203120321053b731b7b0736072b3a072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5a372a172a072b052b271a05132707120721072b571a5b073a172b27171207210b3a771a5a372a1727120721071a5a1723270712072102150 box30328_19_gram47_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x8265658385738273825372536372876286b0537086508230532072103210805365b03150713053203120321053b731b7b0736072b3a072b571a5b073a372a172a072b052b271a051b3a032707120 box30328_19_gram47_run32_eq (box30328_19_gram47_run64_eq))

def box30328_19_gram47 : Tree 12 := .close 71 0x8265658385738273825372536372876286b0537086508230532072103210805365b03150713053203120321053b731b7b0736072b3a072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5a372a172a072b052b271a05132707120721072b571a5b073a172b27171207210b3a771a5a372a1727120721071a5a1723270712072102150
private theorem box30328_19_gram47_checked : box30328_19_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram46_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram47_run (by decide +kernel)

private def box30328_19_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram46_right.bind (run row30328Orientation.signs 5 0x31207210b052a0512150))).map Grid.toRows)
private def box30328_19_gram48_run0 : Option (Grid 12) := box30328_19_gram48_run0Rows.map Grid.ofRows
private theorem box30328_19_gram48_run0_eq : (box30328_19_gram46_right.bind (run row30328Orientation.signs 5 0x31207210b052a0512150)) = box30328_19_gram48_run0 := by decide +kernel

private theorem box30328_19_gram48_run : box30328_19_gram46_right.bind (run row30328Orientation.signs 5 0x31207210b052a0512150) = box30328_19_gram48_run0 :=
  box30328_19_gram48_run0_eq

private def box30328_19_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram48_run0 0 0 0 7 (104195473702612) false).map Grid.toRows)
private def box30328_19_gram48_left : Option (Grid 12) := box30328_19_gram48_leftRows.map Grid.ofRows
private theorem box30328_19_gram48_left_eq : splitChild? row30328Orientation.signs box30328_19_gram48_run0 0 0 0 7 (104195473702612) false = box30328_19_gram48_left := by decide +kernel

private def box30328_19_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram48_run0 0 0 0 7 (104195473702612) true).map Grid.toRows)
private def box30328_19_gram48_right : Option (Grid 12) := box30328_19_gram48_rightRows.map Grid.ofRows
private theorem box30328_19_gram48_right_eq : splitChild? row30328Orientation.signs box30328_19_gram48_run0 0 0 0 7 (104195473702612) true = box30328_19_gram48_right := by decide +kernel

private def box30328_19_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram48_left.bind (run row30328Orientation.signs 29 0xb2656583b27386537253637265b053705320321053b76072b071b3a03170721031b772b571a5b073b3a2a372a172a072b052b271327071207210))).map Grid.toRows)
private def box30328_19_gram49_run0 : Option (Grid 12) := box30328_19_gram49_run0Rows.map Grid.ofRows
private theorem box30328_19_gram49_run0_eq : (box30328_19_gram48_left.bind (run row30328Orientation.signs 29 0xb2656583b27386537253637265b053705320321053b76072b071b3a03170721031b772b571a5b073b3a2a372a172a072b052b271327071207210)) = box30328_19_gram49_run0 := by decide +kernel

private theorem box30328_19_gram49_run : box30328_19_gram48_left.bind (run row30328Orientation.signs 29 0xb2656583b27386537253637265b053705320321053b76072b071b3a03170721031b772b571a5b073b3a2a372a172a072b052b271327071207210) = box30328_19_gram49_run0 :=
  box30328_19_gram49_run0_eq

def box30328_19_gram49 : Tree 12 := .close 29 0xb2656583b27386537253637265b053705320321053b76072b071b3a03170721031b772b571a5b073b3a2a372a172a072b052b271327071207210
private theorem box30328_19_gram49_checked : box30328_19_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram48_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram49_run (by decide +kernel)

private def box30328_19_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram48_right.bind (run row30328Orientation.signs 32 0x82b6b265658386538253637263528650b25082305320321053b765b03170b310721031b771a5b0736072b052b3a0a1207120b210721071a5b0738073b3a26572a372a172a07232707230))).map Grid.toRows)
private def box30328_19_gram50_run0 : Option (Grid 12) := box30328_19_gram50_run0Rows.map Grid.ofRows
private theorem box30328_19_gram50_run0_eq : (box30328_19_gram48_right.bind (run row30328Orientation.signs 32 0x82b6b265658386538253637263528650b25082305320321053b765b03170b310721031b771a5b0736072b052b3a0a1207120b210721071a5b0738073b3a26572a372a172a07232707230)) = box30328_19_gram50_run0 := by decide +kernel

private def box30328_19_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram50_run0.bind (run row30328Orientation.signs 5 0x82b6b265658386538253))).map Grid.toRows)
private def box30328_19_gram50_run32 : Option (Grid 12) := box30328_19_gram50_run32Rows.map Grid.ofRows
private theorem box30328_19_gram50_run32_eq : (box30328_19_gram50_run0.bind (run row30328Orientation.signs 5 0x82b6b265658386538253)) = box30328_19_gram50_run32 := by decide +kernel

private theorem box30328_19_gram50_run : box30328_19_gram48_right.bind (run row30328Orientation.signs 37 0x82b6b265658386538253637263528650b25082305320321053b765b03170b310721031b771a5b0736072b052b3a0a1207120b210721071a5b0738073b3a26572a372a172a07232707230) = box30328_19_gram50_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x82b6b265658386538253637263528650b25082305320321053b765b03170b310721031b771a5b0736072b052b3a0a1207120b210721071a5b0738073b3a26572a372a172a07232707230 box30328_19_gram50_run0_eq (box30328_19_gram50_run32_eq)

def box30328_19_gram50 : Tree 12 := .close 37 0x82b6b265658386538253637263528650b25082305320321053b765b03170b310721031b771a5b0736072b052b3a0a1207120b210721071a5b0738073b3a26572a372a172a07232707230
private theorem box30328_19_gram50_checked : box30328_19_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram48_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram50_run (by decide +kernel)

def box30328_19_gram48 : Tree 12 := .split 5 0x31207210b052a0512150 0 7 (104195473702612) box30328_19_gram49 box30328_19_gram50
private theorem box30328_19_gram48_checked : box30328_19_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram46_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram48_run box30328_19_gram48_left_eq box30328_19_gram48_right_eq box30328_19_gram49_checked box30328_19_gram50_checked

def box30328_19_gram46 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (104195473702612) box30328_19_gram47 box30328_19_gram48
private theorem box30328_19_gram46_checked : box30328_19_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram36_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram46_run box30328_19_gram46_left_eq box30328_19_gram46_right_eq box30328_19_gram47_checked box30328_19_gram48_checked

def box30328_19_gram36 : Tree 12 := .split 3 0x712080737230 5 7 (-186226320703543) box30328_19_gram37 box30328_19_gram46
private theorem box30328_19_gram36_checked : box30328_19_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram30_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram36_run box30328_19_gram36_left_eq box30328_19_gram36_right_eq box30328_19_gram37_checked box30328_19_gram46_checked

def box30328_19_gram30 : Tree 12 := .split 2 0x31202150 0 7 (92719166090920) box30328_19_gram31 box30328_19_gram36
theorem box30328_19_gram30_checked : box30328_19_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram10_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram30_run box30328_19_gram30_left_eq box30328_19_gram30_right_eq box30328_19_gram31_checked box30328_19_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

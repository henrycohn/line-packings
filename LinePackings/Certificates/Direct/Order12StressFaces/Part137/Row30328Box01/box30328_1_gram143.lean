module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_1_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram142_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_1_gram143_run0 : Option (Grid 12) := box30328_1_gram143_run0Rows.map Grid.ofRows
private theorem box30328_1_gram143_run0_eq : (box30328_1_gram142_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_1_gram143_run0 := by decide +kernel

private theorem box30328_1_gram143_run : box30328_1_gram142_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_1_gram143_run0 :=
  box30328_1_gram143_run0_eq

private def box30328_1_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram143_run0 0 0 0 5 (180405787128448) false).map Grid.toRows)
private def box30328_1_gram143_left : Option (Grid 12) := box30328_1_gram143_leftRows.map Grid.ofRows
private theorem box30328_1_gram143_left_eq : splitChild? row30328Orientation.signs box30328_1_gram143_run0 0 0 0 5 (180405787128448) false = box30328_1_gram143_left := by decide +kernel

private def box30328_1_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram143_run0 0 0 0 5 (180405787128448) true).map Grid.toRows)
private def box30328_1_gram143_right : Option (Grid 12) := box30328_1_gram143_rightRows.map Grid.ofRows
private theorem box30328_1_gram143_right_eq : splitChild? row30328Orientation.signs box30328_1_gram143_run0 0 0 0 5 (180405787128448) true = box30328_1_gram143_right := by decide +kernel

private def box30328_1_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram143_left.bind (run row30328Orientation.signs 6 0xb2a1a0516120a1b2b0522150))).map Grid.toRows)
private def box30328_1_gram144_run0 : Option (Grid 12) := box30328_1_gram144_run0Rows.map Grid.ofRows
private theorem box30328_1_gram144_run0_eq : (box30328_1_gram143_left.bind (run row30328Orientation.signs 6 0xb2a1a0516120a1b2b0522150)) = box30328_1_gram144_run0 := by decide +kernel

private theorem box30328_1_gram144_run : box30328_1_gram143_left.bind (run row30328Orientation.signs 6 0xb2a1a0516120a1b2b0522150) = box30328_1_gram144_run0 :=
  box30328_1_gram144_run0_eq

private def box30328_1_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram144_run0 0 0 0 7 (85399659460456) false).map Grid.toRows)
private def box30328_1_gram144_left : Option (Grid 12) := box30328_1_gram144_leftRows.map Grid.ofRows
private theorem box30328_1_gram144_left_eq : splitChild? row30328Orientation.signs box30328_1_gram144_run0 0 0 0 7 (85399659460456) false = box30328_1_gram144_left := by decide +kernel

private def box30328_1_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram144_run0 0 0 0 7 (85399659460456) true).map Grid.toRows)
private def box30328_1_gram144_right : Option (Grid 12) := box30328_1_gram144_rightRows.map Grid.ofRows
private theorem box30328_1_gram144_right_eq : splitChild? row30328Orientation.signs box30328_1_gram144_run0 0 0 0 7 (85399659460456) true = box30328_1_gram144_right := by decide +kernel

private theorem box30328_1_gram145_run : box30328_1_gram144_left.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram144_left :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram144_left

private def box30328_1_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram144_left 0 0 5 7 (-181046125739699) false).map Grid.toRows)
private def box30328_1_gram145_left : Option (Grid 12) := box30328_1_gram145_leftRows.map Grid.ofRows
private theorem box30328_1_gram145_left_eq : splitChild? row30328Orientation.signs box30328_1_gram144_left 0 0 5 7 (-181046125739699) false = box30328_1_gram145_left := by decide +kernel

private def box30328_1_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram144_left 0 0 5 7 (-181046125739699) true).map Grid.toRows)
private def box30328_1_gram145_right : Option (Grid 12) := box30328_1_gram145_rightRows.map Grid.ofRows
private theorem box30328_1_gram145_right_eq : splitChild? row30328Orientation.signs box30328_1_gram144_left 0 0 5 7 (-181046125739699) true = box30328_1_gram145_right := by decide +kernel

private def box30328_1_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram145_left.bind (run row30328Orientation.signs 32 0x9872876287329271984172a032a0813031b782b680b6927691768653a253825365b297a2a37271b086a0b2a082a072a032a0637061a963b882b6927686738073a8538753a25397a2a3726172a0726072b05272a032a0531021ba63b853b7927697a2a3729172a072a051a6b0a1b071b0b2a072a032a0b37063703170b31031b792a697a2b3a2a672a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0a37263726172a0726072b052b071a051a1b071b0b2a072a032a0a37092a672b5a0b571a5b0a5b052a051a6b0a1b0b2a0a0b5b0a56072b052b2a1a051ba21a8b572b5a1b5ba75))).map Grid.toRows)
private def box30328_1_gram146_run0 : Option (Grid 12) := box30328_1_gram146_run0Rows.map Grid.ofRows
private theorem box30328_1_gram146_run0_eq : (box30328_1_gram145_left.bind (run row30328Orientation.signs 32 0x9872876287329271984172a032a0813031b782b680b6927691768653a253825365b297a2a37271b086a0b2a082a072a032a0637061a963b882b6927686738073a8538753a25397a2a3726172a0726072b05272a032a0531021ba63b853b7927697a2a3729172a072a051a6b0a1b071b0b2a072a032a0b37063703170b31031b792a697a2b3a2a672a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0a37263726172a0726072b052b071a051a1b071b0b2a072a032a0a37092a672b5a0b571a5b0a5b052a051a6b0a1b0b2a0a0b5b0a56072b052b2a1a051ba21a8b572b5a1b5ba75)) = box30328_1_gram146_run0 := by decide +kernel

private def box30328_1_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram146_run0.bind (run row30328Orientation.signs 32 0x9872876287329271984172a032a0813031b782b680b6927691768653a253825365b297a2a37271b086a0b2a082a072a032a0637061a963b882b6927686738073a8538753a25397a2a3726172a0726072b05272a032a0531021ba63b853b7927697a2a3729172a072a051a6b0a1b071b0b2a072a032a0b37063703170b31031b792a697a2b3a2a672a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0a37263726172))).map Grid.toRows)
private def box30328_1_gram146_run32 : Option (Grid 12) := box30328_1_gram146_run32Rows.map Grid.ofRows
private theorem box30328_1_gram146_run32_eq : (box30328_1_gram146_run0.bind (run row30328Orientation.signs 32 0x9872876287329271984172a032a0813031b782b680b6927691768653a253825365b297a2a37271b086a0b2a082a072a032a0637061a963b882b6927686738073a8538753a25397a2a3726172a0726072b05272a032a0531021ba63b853b7927697a2a3729172a072a051a6b0a1b071b0b2a072a032a0b37063703170b31031b792a697a2b3a2a672a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0a37263726172)) = box30328_1_gram146_run32 := by decide +kernel

private def box30328_1_gram146_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram146_run32.bind (run row30328Orientation.signs 32 0x9872876287329271984172a032a0813031b782b680b6927691768653a253825365b297a2a37271b086a0b2a082a072a032a0637061a963b882b6927686738073a8538753a25397a2a3726172a0726072b05272a032a0531021ba63b853b7927697a2a3729172a072))).map Grid.toRows)
private def box30328_1_gram146_run64 : Option (Grid 12) := box30328_1_gram146_run64Rows.map Grid.ofRows
private theorem box30328_1_gram146_run64_eq : (box30328_1_gram146_run32.bind (run row30328Orientation.signs 32 0x9872876287329271984172a032a0813031b782b680b6927691768653a253825365b297a2a37271b086a0b2a082a072a032a0637061a963b882b6927686738073a8538753a25397a2a3726172a0726072b05272a032a0531021ba63b853b7927697a2a3729172a072)) = box30328_1_gram146_run64 := by decide +kernel

private def box30328_1_gram146_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram146_run64.bind (run row30328Orientation.signs 20 0x9872876287329271984172a032a0813031b782b680b6927691768653a253825365b297a2a37271b0))).map Grid.toRows)
private def box30328_1_gram146_run96 : Option (Grid 12) := box30328_1_gram146_run96Rows.map Grid.ofRows
private theorem box30328_1_gram146_run96_eq : (box30328_1_gram146_run64.bind (run row30328Orientation.signs 20 0x9872876287329271984172a032a0813031b782b680b6927691768653a253825365b297a2a37271b0)) = box30328_1_gram146_run96 := by decide +kernel

private theorem box30328_1_gram146_run : box30328_1_gram145_left.bind (run row30328Orientation.signs 116 0x9872876287329271984172a032a0813031b782b680b6927691768653a253825365b297a2a37271b086a0b2a082a072a032a0637061a963b882b6927686738073a8538753a25397a2a3726172a0726072b05272a032a0531021ba63b853b7927697a2a3729172a072a051a6b0a1b071b0b2a072a032a0b37063703170b31031b792a697a2b3a2a672a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0a37263726172a0726072b052b071a051a1b071b0b2a072a032a0a37092a672b5a0b571a5b0a5b052a051a6b0a1b0b2a0a0b5b0a56072b052b2a1a051ba21a8b572b5a1b5ba75) = box30328_1_gram146_run96 :=
  run_from_eq row30328Orientation.signs 32 84 0x9872876287329271984172a032a0813031b782b680b6927691768653a253825365b297a2a37271b086a0b2a082a072a032a0637061a963b882b6927686738073a8538753a25397a2a3726172a0726072b05272a032a0531021ba63b853b7927697a2a3729172a072a051a6b0a1b071b0b2a072a032a0b37063703170b31031b792a697a2b3a2a672a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0a37263726172a0726072b052b071a051a1b071b0b2a072a032a0a37092a672b5a0b571a5b0a5b052a051a6b0a1b0b2a0a0b5b0a56072b052b2a1a051ba21a8b572b5a1b5ba75 box30328_1_gram146_run0_eq (run_from_eq row30328Orientation.signs 32 52 0x9872876287329271984172a032a0813031b782b680b6927691768653a253825365b297a2a37271b086a0b2a082a072a032a0637061a963b882b6927686738073a8538753a25397a2a3726172a0726072b05272a032a0531021ba63b853b7927697a2a3729172a072a051a6b0a1b071b0b2a072a032a0b37063703170b31031b792a697a2b3a2a672a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0a37263726172 box30328_1_gram146_run32_eq (run_from_eq row30328Orientation.signs 32 20 0x9872876287329271984172a032a0813031b782b680b6927691768653a253825365b297a2a37271b086a0b2a082a072a032a0637061a963b882b6927686738073a8538753a25397a2a3726172a0726072b05272a032a0531021ba63b853b7927697a2a3729172a072 box30328_1_gram146_run64_eq (box30328_1_gram146_run96_eq)))

def box30328_1_gram146 : Tree 12 := .close 116 0x9872876287329271984172a032a0813031b782b680b6927691768653a253825365b297a2a37271b086a0b2a082a072a032a0637061a963b882b6927686738073a8538753a25397a2a3726172a0726072b05272a032a0531021ba63b853b7927697a2a3729172a072a051a6b0a1b071b0b2a072a032a0b37063703170b31031b792a697a2b3a2a672a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0a37263726172a0726072b052b071a051a1b071b0b2a072a032a0a37092a672b5a0b571a5b0a5b052a051a6b0a1b0b2a0a0b5b0a56072b052b2a1a051ba21a8b572b5a1b5ba75
private theorem box30328_1_gram146_checked : box30328_1_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram146_run (by decide +kernel)

private def box30328_1_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram145_right.bind (run row30328Orientation.signs 32 0x50626071651061a9a672917261726072a6b0a1b071b072a072b597a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a072b052b071a051a1b0b2a072a072b571a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_1_gram147_run0 : Option (Grid 12) := box30328_1_gram147_run0Rows.map Grid.ofRows
private theorem box30328_1_gram147_run0_eq : (box30328_1_gram145_right.bind (run row30328Orientation.signs 32 0x50626071651061a9a672917261726072a6b0a1b071b072a072b597a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a072b052b071a051a1b0b2a072a072b571a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75)) = box30328_1_gram147_run0 := by decide +kernel

private def box30328_1_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram147_run0.bind (run row30328Orientation.signs 16 0x50626071651061a9a672917261726072a6b0a1b071b072a072b597a2a0726072))).map Grid.toRows)
private def box30328_1_gram147_run32 : Option (Grid 12) := box30328_1_gram147_run32Rows.map Grid.ofRows
private theorem box30328_1_gram147_run32_eq : (box30328_1_gram147_run0.bind (run row30328Orientation.signs 16 0x50626071651061a9a672917261726072a6b0a1b071b072a072b597a2a0726072)) = box30328_1_gram147_run32 := by decide +kernel

private theorem box30328_1_gram147_run : box30328_1_gram145_right.bind (run row30328Orientation.signs 48 0x50626071651061a9a672917261726072a6b0a1b071b072a072b597a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a072b052b071a051a1b0b2a072a072b571a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75) = box30328_1_gram147_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x50626071651061a9a672917261726072a6b0a1b071b072a072b597a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a072b052b071a051a1b0b2a072a072b571a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75 box30328_1_gram147_run0_eq (box30328_1_gram147_run32_eq)

def box30328_1_gram147 : Tree 12 := .close 48 0x50626071651061a9a672917261726072a6b0a1b071b072a072b597a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a072b052b071a051a1b0b2a072a072b571a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75
private theorem box30328_1_gram147_checked : box30328_1_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram145_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram147_run (by decide +kernel)

def box30328_1_gram145 : Tree 12 := .split 0 0x0 5 7 (-181046125739699) box30328_1_gram146 box30328_1_gram147
private theorem box30328_1_gram145_checked : box30328_1_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram144_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram145_run box30328_1_gram145_left_eq box30328_1_gram145_right_eq box30328_1_gram146_checked box30328_1_gram147_checked

private def box30328_1_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram144_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_1_gram148_run0 : Option (Grid 12) := box30328_1_gram148_run0Rows.map Grid.ofRows
private theorem box30328_1_gram148_run0_eq : (box30328_1_gram144_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_1_gram148_run0 := by decide +kernel

private theorem box30328_1_gram148_run : box30328_1_gram144_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_1_gram148_run0 :=
  box30328_1_gram148_run0_eq

private def box30328_1_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram148_run0 0 0 5 7 (-181046125739699) false).map Grid.toRows)
private def box30328_1_gram148_left : Option (Grid 12) := box30328_1_gram148_leftRows.map Grid.ofRows
private theorem box30328_1_gram148_left_eq : splitChild? row30328Orientation.signs box30328_1_gram148_run0 0 0 5 7 (-181046125739699) false = box30328_1_gram148_left := by decide +kernel

private def box30328_1_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram148_run0 0 0 5 7 (-181046125739699) true).map Grid.toRows)
private def box30328_1_gram148_right : Option (Grid 12) := box30328_1_gram148_rightRows.map Grid.ofRows
private theorem box30328_1_gram148_right_eq : splitChild? row30328Orientation.signs box30328_1_gram148_run0 0 0 5 7 (-181046125739699) true = box30328_1_gram148_right := by decide +kernel

private def box30328_1_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram148_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_1_gram149_run0 : Option (Grid 12) := box30328_1_gram149_run0Rows.map Grid.ofRows
private theorem box30328_1_gram149_run0_eq : (box30328_1_gram148_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_1_gram149_run0 := by decide +kernel

private theorem box30328_1_gram149_run : box30328_1_gram148_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_1_gram149_run0 :=
  box30328_1_gram149_run0_eq

def box30328_1_gram149 : Tree 12 := .close 1 0x7150
private theorem box30328_1_gram149_checked : box30328_1_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram148_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram149_run (by decide +kernel)

private def box30328_1_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram148_right.bind (run row30328Orientation.signs 32 0x852082b680738653538287628052653263b882b68673825372a032a06370652063b8b3a2a3726072a051a1b082a072a032a08670a8b7a0b5b0a582738073a8538753a3726072b052a051a1b032a05310a37232a03170a3723172b2a072a032a0a0b5b0a5a372b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a0327072b5a0b5b052b2a0a0b5b0a5ba75b052))).map Grid.toRows)
private def box30328_1_gram150_run0 : Option (Grid 12) := box30328_1_gram150_run0Rows.map Grid.ofRows
private theorem box30328_1_gram150_run0_eq : (box30328_1_gram148_right.bind (run row30328Orientation.signs 32 0x852082b680738653538287628052653263b882b68673825372a032a06370652063b8b3a2a3726072a051a1b082a072a032a08670a8b7a0b5b0a582738073a8538753a3726072b052a051a1b032a05310a37232a03170a3723172b2a072a032a0a0b5b0a5a372b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a0327072b5a0b5b052b2a0a0b5b0a5ba75b052)) = box30328_1_gram150_run0 := by decide +kernel

private def box30328_1_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram150_run0.bind (run row30328Orientation.signs 32 0x852082b680738653538287628052653263b882b68673825372a032a06370652063b8b3a2a3726072a051a1b082a072a032a08670a8b7a0b5b0a582738073a8538753a3726072b052a051a1b032a05310a37232a03170a3723172b2a072a032a0a0b5b0a5a372b052a051))).map Grid.toRows)
private def box30328_1_gram150_run32 : Option (Grid 12) := box30328_1_gram150_run32Rows.map Grid.ofRows
private theorem box30328_1_gram150_run32_eq : (box30328_1_gram150_run0.bind (run row30328Orientation.signs 32 0x852082b680738653538287628052653263b882b68673825372a032a06370652063b8b3a2a3726072a051a1b082a072a032a08670a8b7a0b5b0a582738073a8538753a3726072b052a051a1b032a05310a37232a03170a3723172b2a072a032a0a0b5b0a5a372b052a051)) = box30328_1_gram150_run32 := by decide +kernel

private def box30328_1_gram150_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram150_run32.bind (run row30328Orientation.signs 21 0x852082b680738653538287628052653263b882b68673825372a032a06370652063b8b3a2a3726072a051))).map Grid.toRows)
private def box30328_1_gram150_run64 : Option (Grid 12) := box30328_1_gram150_run64Rows.map Grid.ofRows
private theorem box30328_1_gram150_run64_eq : (box30328_1_gram150_run32.bind (run row30328Orientation.signs 21 0x852082b680738653538287628052653263b882b68673825372a032a06370652063b8b3a2a3726072a051)) = box30328_1_gram150_run64 := by decide +kernel

private theorem box30328_1_gram150_run : box30328_1_gram148_right.bind (run row30328Orientation.signs 85 0x852082b680738653538287628052653263b882b68673825372a032a06370652063b8b3a2a3726072a051a1b082a072a032a08670a8b7a0b5b0a582738073a8538753a3726072b052a051a1b032a05310a37232a03170a3723172b2a072a032a0a0b5b0a5a372b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a0327072b5a0b5b052b2a0a0b5b0a5ba75b052) = box30328_1_gram150_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x852082b680738653538287628052653263b882b68673825372a032a06370652063b8b3a2a3726072a051a1b082a072a032a08670a8b7a0b5b0a582738073a8538753a3726072b052a051a1b032a05310a37232a03170a3723172b2a072a032a0a0b5b0a5a372b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a0327072b5a0b5b052b2a0a0b5b0a5ba75b052 box30328_1_gram150_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x852082b680738653538287628052653263b882b68673825372a032a06370652063b8b3a2a3726072a051a1b082a072a032a08670a8b7a0b5b0a582738073a8538753a3726072b052a051a1b032a05310a37232a03170a3723172b2a072a032a0a0b5b0a5a372b052a051 box30328_1_gram150_run32_eq (box30328_1_gram150_run64_eq))

def box30328_1_gram150 : Tree 12 := .close 85 0x852082b680738653538287628052653263b882b68673825372a032a06370652063b8b3a2a3726072a051a1b082a072a032a08670a8b7a0b5b0a582738073a8538753a3726072b052a051a1b032a05310a37232a03170a3723172b2a072a032a0a0b5b0a5a372b052a051a1b071b0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a0327072b5a0b5b052b2a0a0b5b0a5ba75b052
private theorem box30328_1_gram150_checked : box30328_1_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram148_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram150_run (by decide +kernel)

def box30328_1_gram148 : Tree 12 := .split 1 0xa073 5 7 (-181046125739699) box30328_1_gram149 box30328_1_gram150
private theorem box30328_1_gram148_checked : box30328_1_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram144_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram148_run box30328_1_gram148_left_eq box30328_1_gram148_right_eq box30328_1_gram149_checked box30328_1_gram150_checked

def box30328_1_gram144 : Tree 12 := .split 6 0xb2a1a0516120a1b2b0522150 0 7 (85399659460456) box30328_1_gram145 box30328_1_gram148
private theorem box30328_1_gram144_checked : box30328_1_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram143_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram144_run box30328_1_gram144_left_eq box30328_1_gram144_right_eq box30328_1_gram145_checked box30328_1_gram148_checked

private def box30328_1_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram143_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_1_gram151_run0 : Option (Grid 12) := box30328_1_gram151_run0Rows.map Grid.ofRows
private theorem box30328_1_gram151_run0_eq : (box30328_1_gram143_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_1_gram151_run0 := by decide +kernel

private theorem box30328_1_gram151_run : box30328_1_gram143_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_1_gram151_run0 :=
  box30328_1_gram151_run0_eq

private def box30328_1_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram151_run0 0 0 0 7 (85399659460456) false).map Grid.toRows)
private def box30328_1_gram151_left : Option (Grid 12) := box30328_1_gram151_leftRows.map Grid.ofRows
private theorem box30328_1_gram151_left_eq : splitChild? row30328Orientation.signs box30328_1_gram151_run0 0 0 0 7 (85399659460456) false = box30328_1_gram151_left := by decide +kernel

private def box30328_1_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram151_run0 0 0 0 7 (85399659460456) true).map Grid.toRows)
private def box30328_1_gram151_right : Option (Grid 12) := box30328_1_gram151_rightRows.map Grid.ofRows
private theorem box30328_1_gram151_right_eq : splitChild? row30328Orientation.signs box30328_1_gram151_run0 0 0 0 7 (85399659460456) true = box30328_1_gram151_right := by decide +kernel

private theorem box30328_1_gram152_run : box30328_1_gram151_left.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram151_left :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram151_left

private def box30328_1_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram151_left 0 0 5 7 (-181046125739699) false).map Grid.toRows)
private def box30328_1_gram152_left : Option (Grid 12) := box30328_1_gram152_leftRows.map Grid.ofRows
private theorem box30328_1_gram152_left_eq : splitChild? row30328Orientation.signs box30328_1_gram151_left 0 0 5 7 (-181046125739699) false = box30328_1_gram152_left := by decide +kernel

private def box30328_1_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram151_left 0 0 5 7 (-181046125739699) true).map Grid.toRows)
private def box30328_1_gram152_right : Option (Grid 12) := box30328_1_gram152_rightRows.map Grid.ofRows
private theorem box30328_1_gram152_right_eq : splitChild? row30328Orientation.signs box30328_1_gram151_left 0 0 5 7 (-181046125739699) true = box30328_1_gram152_right := by decide +kernel

private def box30328_1_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram152_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_1_gram153_run0 : Option (Grid 12) := box30328_1_gram153_run0Rows.map Grid.ofRows
private theorem box30328_1_gram153_run0_eq : (box30328_1_gram152_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_1_gram153_run0 := by decide +kernel

private theorem box30328_1_gram153_run : box30328_1_gram152_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_1_gram153_run0 :=
  box30328_1_gram153_run0_eq

def box30328_1_gram153 : Tree 12 := .close 1 0x7150
private theorem box30328_1_gram153_checked : box30328_1_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram152_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram153_run (by decide +kernel)

private def box30328_1_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram152_right.bind (run row30328Orientation.signs 32 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba63b853b792a686738753b0a2a6723172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021bab0a23172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a072a0b1b071ba21a1b071b0b2a072a0b0a2a072a0b1b071ba21a1b071b0b2a0b0a2a0b1b071ba21a1b071b0b2a072a021ba72b5a0b571a5b0a5b0a2a0b1ba21a1b0b2a0b0a26372a0b17251a1b0b2a0327072b5a0b571a5a1b2b052b2a121baa1b5b0a5ba75))).map Grid.toRows)
private def box30328_1_gram154_run0 : Option (Grid 12) := box30328_1_gram154_run0Rows.map Grid.ofRows
private theorem box30328_1_gram154_run0_eq : (box30328_1_gram152_right.bind (run row30328Orientation.signs 32 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba63b853b792a686738753b0a2a6723172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021bab0a23172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a072a0b1b071ba21a1b071b0b2a072a0b0a2a072a0b1b071ba21a1b071b0b2a0b0a2a0b1b071ba21a1b071b0b2a072a021ba72b5a0b571a5b0a5b0a2a0b1ba21a1b0b2a0b0a26372a0b17251a1b0b2a0327072b5a0b571a5a1b2b052b2a121baa1b5b0a5ba75)) = box30328_1_gram154_run0 := by decide +kernel

private def box30328_1_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram154_run0.bind (run row30328Orientation.signs 32 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba63b853b792a686738753b0a2a6723172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021bab0a23172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a072a0b1b071ba21a1b071b0b2a072a0b0a2a072a0b1b071ba21a1b071b0b2a0b0a2a0b1b071))).map Grid.toRows)
private def box30328_1_gram154_run32 : Option (Grid 12) := box30328_1_gram154_run32Rows.map Grid.ofRows
private theorem box30328_1_gram154_run32_eq : (box30328_1_gram154_run0.bind (run row30328Orientation.signs 32 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba63b853b792a686738753b0a2a6723172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021bab0a23172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a072a0b1b071ba21a1b071b0b2a072a0b0a2a072a0b1b071ba21a1b071b0b2a0b0a2a0b1b071)) = box30328_1_gram154_run32 := by decide +kernel

private def box30328_1_gram154_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram154_run32.bind (run row30328Orientation.signs 32 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba63b853b792a686738753b0a2a6723172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba))).map Grid.toRows)
private def box30328_1_gram154_run64 : Option (Grid 12) := box30328_1_gram154_run64Rows.map Grid.ofRows
private theorem box30328_1_gram154_run64_eq : (box30328_1_gram154_run32.bind (run row30328Orientation.signs 32 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba63b853b792a686738753b0a2a6723172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba)) = box30328_1_gram154_run64 := by decide +kernel

private def box30328_1_gram154_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram154_run64.bind (run row30328Orientation.signs 32 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071))).map Grid.toRows)
private def box30328_1_gram154_run96 : Option (Grid 12) := box30328_1_gram154_run96Rows.map Grid.ofRows
private theorem box30328_1_gram154_run96_eq : (box30328_1_gram154_run64.bind (run row30328Orientation.signs 32 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071)) = box30328_1_gram154_run96 := by decide +kernel

private def box30328_1_gram154_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram154_run96.bind (run row30328Orientation.signs 12 0x61a963b892a621768673a6b0a1b072a06370b31061a963b8))).map Grid.toRows)
private def box30328_1_gram154_run128 : Option (Grid 12) := box30328_1_gram154_run128Rows.map Grid.ofRows
private theorem box30328_1_gram154_run128_eq : (box30328_1_gram154_run96.bind (run row30328Orientation.signs 12 0x61a963b892a621768673a6b0a1b072a06370b31061a963b8)) = box30328_1_gram154_run128 := by decide +kernel

private theorem box30328_1_gram154_run : box30328_1_gram152_right.bind (run row30328Orientation.signs 140 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba63b853b792a686738753b0a2a6723172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021bab0a23172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a072a0b1b071ba21a1b071b0b2a072a0b0a2a072a0b1b071ba21a1b071b0b2a0b0a2a0b1b071ba21a1b071b0b2a072a021ba72b5a0b571a5b0a5b0a2a0b1ba21a1b0b2a0b0a26372a0b17251a1b0b2a0327072b5a0b571a5a1b2b052b2a121baa1b5b0a5ba75) = box30328_1_gram154_run128 :=
  run_from_eq row30328Orientation.signs 32 108 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba63b853b792a686738753b0a2a6723172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021bab0a23172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a072a0b1b071ba21a1b071b0b2a072a0b0a2a072a0b1b071ba21a1b071b0b2a0b0a2a0b1b071ba21a1b071b0b2a072a021ba72b5a0b571a5b0a5b0a2a0b1ba21a1b0b2a0b0a26372a0b17251a1b0b2a0327072b5a0b571a5a1b2b052b2a121baa1b5b0a5ba75 box30328_1_gram154_run0_eq (run_from_eq row30328Orientation.signs 32 76 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba63b853b792a686738753b0a2a6723172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021bab0a23172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a072a0b1b071ba21a1b071b0b2a072a0b0a2a072a0b1b071ba21a1b071b0b2a0b0a2a0b1b071 box30328_1_gram154_run32_eq (run_from_eq row30328Orientation.signs 32 44 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba63b853b792a686738753b0a2a6723172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba box30328_1_gram154_run64_eq (run_from_eq row30328Orientation.signs 32 12 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071 box30328_1_gram154_run96_eq (box30328_1_gram154_run128_eq))))

private def box30328_1_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram154_run128 0 0 0 5 (192281553086947) false).map Grid.toRows)
private def box30328_1_gram154_left : Option (Grid 12) := box30328_1_gram154_leftRows.map Grid.ofRows
private theorem box30328_1_gram154_left_eq : splitChild? row30328Orientation.signs box30328_1_gram154_run128 0 0 0 5 (192281553086947) false = box30328_1_gram154_left := by decide +kernel

private def box30328_1_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram154_run128 0 0 0 5 (192281553086947) true).map Grid.toRows)
private def box30328_1_gram154_right : Option (Grid 12) := box30328_1_gram154_rightRows.map Grid.ofRows
private theorem box30328_1_gram154_right_eq : splitChild? row30328Orientation.signs box30328_1_gram154_run128 0 0 0 5 (192281553086947) true = box30328_1_gram154_right := by decide +kernel

private def box30328_1_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram154_left.bind (run row30328Orientation.signs 20 0x9184987291728172873282a032a0a830873082b680b68073a853865397a2a372a2b1a05121506520))).map Grid.toRows)
private def box30328_1_gram155_run0 : Option (Grid 12) := box30328_1_gram155_run0Rows.map Grid.ofRows
private theorem box30328_1_gram155_run0_eq : (box30328_1_gram154_left.bind (run row30328Orientation.signs 20 0x9184987291728172873282a032a0a830873082b680b68073a853865397a2a372a2b1a05121506520)) = box30328_1_gram155_run0 := by decide +kernel

private theorem box30328_1_gram155_run : box30328_1_gram154_left.bind (run row30328Orientation.signs 20 0x9184987291728172873282a032a0a830873082b680b68073a853865397a2a372a2b1a05121506520) = box30328_1_gram155_run0 :=
  box30328_1_gram155_run0_eq

def box30328_1_gram155 : Tree 12 := .close 20 0x9184987291728172873282a032a0a830873082b680b68073a853865397a2a372a2b1a05121506520
private theorem box30328_1_gram155_checked : box30328_1_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram154_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram155_run (by decide +kernel)

private def box30328_1_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram154_right.bind (run row30328Orientation.signs 21 0x7196917676b571656583865365b297a2657263726172a2b1b27172617621537032707250715021505310))).map Grid.toRows)
private def box30328_1_gram156_run0 : Option (Grid 12) := box30328_1_gram156_run0Rows.map Grid.ofRows
private theorem box30328_1_gram156_run0_eq : (box30328_1_gram154_right.bind (run row30328Orientation.signs 21 0x7196917676b571656583865365b297a2657263726172a2b1b27172617621537032707250715021505310)) = box30328_1_gram156_run0 := by decide +kernel

private theorem box30328_1_gram156_run : box30328_1_gram154_right.bind (run row30328Orientation.signs 21 0x7196917676b571656583865365b297a2657263726172a2b1b27172617621537032707250715021505310) = box30328_1_gram156_run0 :=
  box30328_1_gram156_run0_eq

def box30328_1_gram156 : Tree 12 := .close 21 0x7196917676b571656583865365b297a2657263726172a2b1b27172617621537032707250715021505310
private theorem box30328_1_gram156_checked : box30328_1_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram154_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram156_run (by decide +kernel)

def box30328_1_gram154 : Tree 12 := .split 140 0x61a963b892a621768673a6b0a1b072a06370b31061a963b886738753b0a2a672917261723172a0726072a0b1b071ba21a6b0a1b071b0b2a072a063703270b310531063b853b78673875397a2b0a23172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021ba63b853b792a686738753b0a2a6723172a0726072a0b1b071ba21a1b071b0b2a072a063703270b310531021bab0a23172a0726072a0b1b071ba21a1b071b0b2a072a03270b0a2a072a0b1b071ba21a1b071b0b2a072a0b0a2a072a0b1b071ba21a1b071b0b2a0b0a2a0b1b071ba21a1b071b0b2a072a021ba72b5a0b571a5b0a5b0a2a0b1ba21a1b0b2a0b0a26372a0b17251a1b0b2a0327072b5a0b571a5a1b2b052b2a121baa1b5b0a5ba75 0 5 (192281553086947) box30328_1_gram155 box30328_1_gram156
private theorem box30328_1_gram154_checked : box30328_1_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram152_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram154_run box30328_1_gram154_left_eq box30328_1_gram154_right_eq box30328_1_gram155_checked box30328_1_gram156_checked

def box30328_1_gram152 : Tree 12 := .split 0 0x0 5 7 (-181046125739699) box30328_1_gram153 box30328_1_gram154
private theorem box30328_1_gram152_checked : box30328_1_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram151_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram152_run box30328_1_gram152_left_eq box30328_1_gram152_right_eq box30328_1_gram153_checked box30328_1_gram154_checked

private def box30328_1_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram151_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_1_gram157_run0 : Option (Grid 12) := box30328_1_gram157_run0Rows.map Grid.ofRows
private theorem box30328_1_gram157_run0_eq : (box30328_1_gram151_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_1_gram157_run0 := by decide +kernel

private theorem box30328_1_gram157_run : box30328_1_gram151_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_1_gram157_run0 :=
  box30328_1_gram157_run0_eq

def box30328_1_gram157 : Tree 12 := .close 1 0x7150
private theorem box30328_1_gram157_checked : box30328_1_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram151_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram157_run (by decide +kernel)

def box30328_1_gram151 : Tree 12 := .split 2 0x61202150 0 7 (85399659460456) box30328_1_gram152 box30328_1_gram157
private theorem box30328_1_gram151_checked : box30328_1_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram143_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram151_run box30328_1_gram151_left_eq box30328_1_gram151_right_eq box30328_1_gram152_checked box30328_1_gram157_checked

def box30328_1_gram143 : Tree 12 := .split 1 0xba75 0 5 (180405787128448) box30328_1_gram144 box30328_1_gram151
theorem box30328_1_gram143_checked : box30328_1_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram142_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram143_run box30328_1_gram143_left_eq box30328_1_gram143_right_eq box30328_1_gram144_checked box30328_1_gram151_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

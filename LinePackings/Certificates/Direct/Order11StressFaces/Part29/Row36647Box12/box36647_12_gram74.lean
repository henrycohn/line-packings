module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram58_right.bind (run row36647Orientation.signs 2 0x21656152))).map Grid.toRows)
private def box36647_12_gram74_run0 : Option (Grid 11) := box36647_12_gram74_run0Rows.map Grid.ofRows
private theorem box36647_12_gram74_run0_eq : (box36647_12_gram58_right.bind (run row36647Orientation.signs 2 0x21656152)) = box36647_12_gram74_run0 := by decide +kernel

private theorem box36647_12_gram74_run : box36647_12_gram58_right.bind (run row36647Orientation.signs 2 0x21656152) = box36647_12_gram74_run0 :=
  box36647_12_gram74_run0_eq

private def box36647_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram74_run0 0 0 4 5 (38253123114217) false).map Grid.toRows)
private def box36647_12_gram74_left : Option (Grid 11) := box36647_12_gram74_leftRows.map Grid.ofRows
private theorem box36647_12_gram74_left_eq : splitChild? row36647Orientation.signs box36647_12_gram74_run0 0 0 4 5 (38253123114217) false = box36647_12_gram74_left := by decide +kernel

private def box36647_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram74_run0 0 0 4 5 (38253123114217) true).map Grid.toRows)
private def box36647_12_gram74_right : Option (Grid 11) := box36647_12_gram74_rightRows.map Grid.ofRows
private theorem box36647_12_gram74_right_eq : splitChild? row36647Orientation.signs box36647_12_gram74_run0 0 0 4 5 (38253123114217) true = box36647_12_gram74_right := by decide +kernel

private def box36647_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram74_left.bind (run row36647Orientation.signs 2 0x42654251))).map Grid.toRows)
private def box36647_12_gram75_run0 : Option (Grid 11) := box36647_12_gram75_run0Rows.map Grid.ofRows
private theorem box36647_12_gram75_run0_eq : (box36647_12_gram74_left.bind (run row36647Orientation.signs 2 0x42654251)) = box36647_12_gram75_run0 := by decide +kernel

private theorem box36647_12_gram75_run : box36647_12_gram74_left.bind (run row36647Orientation.signs 2 0x42654251) = box36647_12_gram75_run0 :=
  box36647_12_gram75_run0_eq

private def box36647_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram75_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram75_left : Option (Grid 11) := box36647_12_gram75_leftRows.map Grid.ofRows
private theorem box36647_12_gram75_left_eq : splitChild? row36647Orientation.signs box36647_12_gram75_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram75_left := by decide +kernel

private def box36647_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram75_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram75_right : Option (Grid 11) := box36647_12_gram75_rightRows.map Grid.ofRows
private theorem box36647_12_gram75_right_eq : splitChild? row36647Orientation.signs box36647_12_gram75_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram75_right := by decide +kernel

private def box36647_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram75_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6819485649254915486949564))).map Grid.toRows)
private def box36647_12_gram76_run0 : Option (Grid 11) := box36647_12_gram76_run0Rows.map Grid.ofRows
private theorem box36647_12_gram76_run0_eq : (box36647_12_gram75_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6819485649254915486949564)) = box36647_12_gram76_run0 := by decide +kernel

private def box36647_12_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram76_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_12_gram76_run8 : Option (Grid 11) := box36647_12_gram76_run8Rows.map Grid.ofRows
private theorem box36647_12_gram76_run8_eq : (box36647_12_gram76_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6)) = box36647_12_gram76_run8 := by decide +kernel

private def box36647_12_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram76_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_12_gram76_run16 : Option (Grid 11) := box36647_12_gram76_run16Rows.map Grid.ofRows
private theorem box36647_12_gram76_run16_eq : (box36647_12_gram76_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_12_gram76_run16 := by decide +kernel

private theorem box36647_12_gram76_run : box36647_12_gram75_left.bind (run row36647Orientation.signs 17 0x85a6865485a6865485a6865485a6865485a6865485a6819485649254915486949564) = box36647_12_gram76_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a6865485a6865485a6865485a6865485a6865485a6819485649254915486949564 box36647_12_gram76_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6865485a6865485a6865485a6865485a6 box36647_12_gram76_run8_eq (box36647_12_gram76_run16_eq))

private def box36647_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram76_run16 0 0 5 6 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram76_left : Option (Grid 11) := box36647_12_gram76_leftRows.map Grid.ofRows
private theorem box36647_12_gram76_left_eq : splitChild? row36647Orientation.signs box36647_12_gram76_run16 0 0 5 6 (87961694398547) false = box36647_12_gram76_left := by decide +kernel

private def box36647_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram76_run16 0 0 5 6 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram76_right : Option (Grid 11) := box36647_12_gram76_rightRows.map Grid.ofRows
private theorem box36647_12_gram76_right_eq : splitChild? row36647Orientation.signs box36647_12_gram76_run16 0 0 5 6 (87961694398547) true = box36647_12_gram76_right := by decide +kernel

private def box36647_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram76_left.bind (run row36647Orientation.signs 8 0x7231213071203120321021656194918472543254715431547083879274924382804143a8539782a6865492547254815493824051502185a682a642a67495a465a26542658165216598649564856486546154))).map Grid.toRows)
private def box36647_12_gram77_run0 : Option (Grid 11) := box36647_12_gram77_run0Rows.map Grid.ofRows
private theorem box36647_12_gram77_run0_eq : (box36647_12_gram76_left.bind (run row36647Orientation.signs 8 0x7231213071203120321021656194918472543254715431547083879274924382804143a8539782a6865492547254815493824051502185a682a642a67495a465a26542658165216598649564856486546154)) = box36647_12_gram77_run0 := by decide +kernel

private def box36647_12_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram77_run0.bind (run row36647Orientation.signs 8 0x7231213071203120321021656194918472543254715431547083879274924382804143a8539782a6865492547254815493824051502185a682a642a67495a465a265))).map Grid.toRows)
private def box36647_12_gram77_run8 : Option (Grid 11) := box36647_12_gram77_run8Rows.map Grid.ofRows
private theorem box36647_12_gram77_run8_eq : (box36647_12_gram77_run0.bind (run row36647Orientation.signs 8 0x7231213071203120321021656194918472543254715431547083879274924382804143a8539782a6865492547254815493824051502185a682a642a67495a465a265)) = box36647_12_gram77_run8 := by decide +kernel

private def box36647_12_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram77_run8.bind (run row36647Orientation.signs 8 0x7231213071203120321021656194918472543254715431547083879274924382804143a8539782a686549254725481549382))).map Grid.toRows)
private def box36647_12_gram77_run16 : Option (Grid 11) := box36647_12_gram77_run16Rows.map Grid.ofRows
private theorem box36647_12_gram77_run16_eq : (box36647_12_gram77_run8.bind (run row36647Orientation.signs 8 0x7231213071203120321021656194918472543254715431547083879274924382804143a8539782a686549254725481549382)) = box36647_12_gram77_run16 := by decide +kernel

private def box36647_12_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram77_run16.bind (run row36647Orientation.signs 8 0x72312130712031203210216561949184725432547154315470838792749243828041))).map Grid.toRows)
private def box36647_12_gram77_run24 : Option (Grid 11) := box36647_12_gram77_run24Rows.map Grid.ofRows
private theorem box36647_12_gram77_run24_eq : (box36647_12_gram77_run16.bind (run row36647Orientation.signs 8 0x72312130712031203210216561949184725432547154315470838792749243828041)) = box36647_12_gram77_run24 := by decide +kernel

private def box36647_12_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram77_run24.bind (run row36647Orientation.signs 8 0x723121307120312032102165619491847254))).map Grid.toRows)
private def box36647_12_gram77_run32 : Option (Grid 11) := box36647_12_gram77_run32Rows.map Grid.ofRows
private theorem box36647_12_gram77_run32_eq : (box36647_12_gram77_run24.bind (run row36647Orientation.signs 8 0x723121307120312032102165619491847254)) = box36647_12_gram77_run32 := by decide +kernel

private def box36647_12_gram77_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram77_run32.bind (run row36647Orientation.signs 1 0x7231))).map Grid.toRows)
private def box36647_12_gram77_run40 : Option (Grid 11) := box36647_12_gram77_run40Rows.map Grid.ofRows
private theorem box36647_12_gram77_run40_eq : (box36647_12_gram77_run32.bind (run row36647Orientation.signs 1 0x7231)) = box36647_12_gram77_run40 := by decide +kernel

private theorem box36647_12_gram77_run : box36647_12_gram76_left.bind (run row36647Orientation.signs 41 0x7231213071203120321021656194918472543254715431547083879274924382804143a8539782a6865492547254815493824051502185a682a642a67495a465a26542658165216598649564856486546154) = box36647_12_gram77_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x7231213071203120321021656194918472543254715431547083879274924382804143a8539782a6865492547254815493824051502185a682a642a67495a465a26542658165216598649564856486546154 box36647_12_gram77_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x7231213071203120321021656194918472543254715431547083879274924382804143a8539782a6865492547254815493824051502185a682a642a67495a465a265 box36647_12_gram77_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x7231213071203120321021656194918472543254715431547083879274924382804143a8539782a686549254725481549382 box36647_12_gram77_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x72312130712031203210216561949184725432547154315470838792749243828041 box36647_12_gram77_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x723121307120312032102165619491847254 box36647_12_gram77_run32_eq (box36647_12_gram77_run40_eq)))))

def box36647_12_gram77 : Tree 11 := .close 41 0x7231213071203120321021656194918472543254715431547083879274924382804143a8539782a6865492547254815493824051502185a682a642a67495a465a26542658165216598649564856486546154
private theorem box36647_12_gram77_checked : box36647_12_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram76_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram77_run (by decide +kernel)

private def box36647_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram76_right.bind (run row36647Orientation.signs 8 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a8539785a68754865492547254815493824051502185a682a642a681a67495a465a2654265a165216598649564865461546152))).map Grid.toRows)
private def box36647_12_gram78_run0 : Option (Grid 11) := box36647_12_gram78_run0Rows.map Grid.ofRows
private theorem box36647_12_gram78_run0_eq : (box36647_12_gram76_right.bind (run row36647Orientation.signs 8 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a8539785a68754865492547254815493824051502185a682a642a681a67495a465a2654265a165216598649564865461546152)) = box36647_12_gram78_run0 := by decide +kernel

private def box36647_12_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram78_run0.bind (run row36647Orientation.signs 8 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a8539785a68754865492547254815493824051502185a682a642a681a67495a465a265))).map Grid.toRows)
private def box36647_12_gram78_run8 : Option (Grid 11) := box36647_12_gram78_run8Rows.map Grid.ofRows
private theorem box36647_12_gram78_run8_eq : (box36647_12_gram78_run0.bind (run row36647Orientation.signs 8 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a8539785a68754865492547254815493824051502185a682a642a681a67495a465a265)) = box36647_12_gram78_run8 := by decide +kernel

private def box36647_12_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram78_run8.bind (run row36647Orientation.signs 8 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a8539785a68754865492547254815493824051))).map Grid.toRows)
private def box36647_12_gram78_run16 : Option (Grid 11) := box36647_12_gram78_run16Rows.map Grid.ofRows
private theorem box36647_12_gram78_run16_eq : (box36647_12_gram78_run8.bind (run row36647Orientation.signs 8 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a8539785a68754865492547254815493824051)) = box36647_12_gram78_run16 := by decide +kernel

private def box36647_12_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram78_run16.bind (run row36647Orientation.signs 8 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a85397))).map Grid.toRows)
private def box36647_12_gram78_run24 : Option (Grid 11) := box36647_12_gram78_run24Rows.map Grid.ofRows
private theorem box36647_12_gram78_run24_eq : (box36647_12_gram78_run16.bind (run row36647Orientation.signs 8 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a85397)) = box36647_12_gram78_run24 := by decide +kernel

private def box36647_12_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram78_run24.bind (run row36647Orientation.signs 8 0x43854375746576948573745374925342327087208210539785a682a6938543859864))).map Grid.toRows)
private def box36647_12_gram78_run32 : Option (Grid 11) := box36647_12_gram78_run32Rows.map Grid.ofRows
private theorem box36647_12_gram78_run32_eq : (box36647_12_gram78_run24.bind (run row36647Orientation.signs 8 0x43854375746576948573745374925342327087208210539785a682a6938543859864)) = box36647_12_gram78_run32 := by decide +kernel

private def box36647_12_gram78_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram78_run32.bind (run row36647Orientation.signs 8 0x438543757465769485737453749253423270))).map Grid.toRows)
private def box36647_12_gram78_run40 : Option (Grid 11) := box36647_12_gram78_run40Rows.map Grid.ofRows
private theorem box36647_12_gram78_run40_eq : (box36647_12_gram78_run32.bind (run row36647Orientation.signs 8 0x438543757465769485737453749253423270)) = box36647_12_gram78_run40 := by decide +kernel

private def box36647_12_gram78_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram78_run40.bind (run row36647Orientation.signs 1 0x4385))).map Grid.toRows)
private def box36647_12_gram78_run48 : Option (Grid 11) := box36647_12_gram78_run48Rows.map Grid.ofRows
private theorem box36647_12_gram78_run48_eq : (box36647_12_gram78_run40.bind (run row36647Orientation.signs 1 0x4385)) = box36647_12_gram78_run48 := by decide +kernel

private theorem box36647_12_gram78_run : box36647_12_gram76_right.bind (run row36647Orientation.signs 49 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a8539785a68754865492547254815493824051502185a682a642a681a67495a465a2654265a165216598649564865461546152) = box36647_12_gram78_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a8539785a68754865492547254815493824051502185a682a642a681a67495a465a2654265a165216598649564865461546152 box36647_12_gram78_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a8539785a68754865492547254815493824051502185a682a642a681a67495a465a265 box36647_12_gram78_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a8539785a68754865492547254815493824051 box36647_12_gram78_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a85397 box36647_12_gram78_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x43854375746576948573745374925342327087208210539785a682a6938543859864 box36647_12_gram78_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x438543757465769485737453749253423270 box36647_12_gram78_run40_eq (box36647_12_gram78_run48_eq))))))

def box36647_12_gram78 : Tree 11 := .close 49 0x43854375746576948573745374925342327087208210539785a682a693854385986487548654725470837492804143a8539785a68754865492547254815493824051502185a682a642a681a67495a465a2654265a165216598649564865461546152
private theorem box36647_12_gram78_checked : box36647_12_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram76_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram78_run (by decide +kernel)

def box36647_12_gram76 : Tree 11 := .split 17 0x85a6865485a6865485a6865485a6865485a6865485a6819485649254915486949564 5 6 (87961694398547) box36647_12_gram77 box36647_12_gram78
private theorem box36647_12_gram76_checked : box36647_12_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram75_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram76_run box36647_12_gram76_left_eq box36647_12_gram76_right_eq box36647_12_gram77_checked box36647_12_gram78_checked

private def box36647_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram75_right.bind (run row36647Orientation.signs 3 0x85a686a4a465))).map Grid.toRows)
private def box36647_12_gram79_run0 : Option (Grid 11) := box36647_12_gram79_run0Rows.map Grid.ofRows
private theorem box36647_12_gram79_run0_eq : (box36647_12_gram75_right.bind (run row36647Orientation.signs 3 0x85a686a4a465)) = box36647_12_gram79_run0 := by decide +kernel

private theorem box36647_12_gram79_run : box36647_12_gram75_right.bind (run row36647Orientation.signs 3 0x85a686a4a465) = box36647_12_gram79_run0 :=
  box36647_12_gram79_run0_eq

private def box36647_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram79_run0 0 0 5 6 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram79_left : Option (Grid 11) := box36647_12_gram79_leftRows.map Grid.ofRows
private theorem box36647_12_gram79_left_eq : splitChild? row36647Orientation.signs box36647_12_gram79_run0 0 0 5 6 (87961694398547) false = box36647_12_gram79_left := by decide +kernel

private def box36647_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram79_run0 0 0 5 6 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram79_right : Option (Grid 11) := box36647_12_gram79_rightRows.map Grid.ofRows
private theorem box36647_12_gram79_right_eq : splitChild? row36647Orientation.signs box36647_12_gram79_run0 0 0 5 6 (87961694398547) true = box36647_12_gram79_right := by decide +kernel

private def box36647_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram79_left.bind (run row36647Orientation.signs 8 0x721071547083749280929072874282a68654725470838273749287429041804185a682a681a6986486549254725491544051502185a67495a2654265a16521659564865461546152))).map Grid.toRows)
private def box36647_12_gram80_run0 : Option (Grid 11) := box36647_12_gram80_run0Rows.map Grid.ofRows
private theorem box36647_12_gram80_run0_eq : (box36647_12_gram79_left.bind (run row36647Orientation.signs 8 0x721071547083749280929072874282a68654725470838273749287429041804185a682a681a6986486549254725491544051502185a67495a2654265a16521659564865461546152)) = box36647_12_gram80_run0 := by decide +kernel

private def box36647_12_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram80_run0.bind (run row36647Orientation.signs 8 0x721071547083749280929072874282a68654725470838273749287429041804185a682a681a6986486549254725491544051502185a67495))).map Grid.toRows)
private def box36647_12_gram80_run8 : Option (Grid 11) := box36647_12_gram80_run8Rows.map Grid.ofRows
private theorem box36647_12_gram80_run8_eq : (box36647_12_gram80_run0.bind (run row36647Orientation.signs 8 0x721071547083749280929072874282a68654725470838273749287429041804185a682a681a6986486549254725491544051502185a67495)) = box36647_12_gram80_run8 := by decide +kernel

private def box36647_12_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram80_run8.bind (run row36647Orientation.signs 8 0x721071547083749280929072874282a68654725470838273749287429041804185a682a681a69864))).map Grid.toRows)
private def box36647_12_gram80_run16 : Option (Grid 11) := box36647_12_gram80_run16Rows.map Grid.ofRows
private theorem box36647_12_gram80_run16_eq : (box36647_12_gram80_run8.bind (run row36647Orientation.signs 8 0x721071547083749280929072874282a68654725470838273749287429041804185a682a681a69864)) = box36647_12_gram80_run16 := by decide +kernel

private def box36647_12_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram80_run16.bind (run row36647Orientation.signs 8 0x721071547083749280929072874282a68654725470838273))).map Grid.toRows)
private def box36647_12_gram80_run24 : Option (Grid 11) := box36647_12_gram80_run24Rows.map Grid.ofRows
private theorem box36647_12_gram80_run24_eq : (box36647_12_gram80_run16.bind (run row36647Orientation.signs 8 0x721071547083749280929072874282a68654725470838273)) = box36647_12_gram80_run24 := by decide +kernel

private def box36647_12_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram80_run24.bind (run row36647Orientation.signs 4 0x7210715470837492))).map Grid.toRows)
private def box36647_12_gram80_run32 : Option (Grid 11) := box36647_12_gram80_run32Rows.map Grid.ofRows
private theorem box36647_12_gram80_run32_eq : (box36647_12_gram80_run24.bind (run row36647Orientation.signs 4 0x7210715470837492)) = box36647_12_gram80_run32 := by decide +kernel

private theorem box36647_12_gram80_run : box36647_12_gram79_left.bind (run row36647Orientation.signs 36 0x721071547083749280929072874282a68654725470838273749287429041804185a682a681a6986486549254725491544051502185a67495a2654265a16521659564865461546152) = box36647_12_gram80_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x721071547083749280929072874282a68654725470838273749287429041804185a682a681a6986486549254725491544051502185a67495a2654265a16521659564865461546152 box36647_12_gram80_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x721071547083749280929072874282a68654725470838273749287429041804185a682a681a6986486549254725491544051502185a67495 box36647_12_gram80_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x721071547083749280929072874282a68654725470838273749287429041804185a682a681a69864 box36647_12_gram80_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x721071547083749280929072874282a68654725470838273 box36647_12_gram80_run24_eq (box36647_12_gram80_run32_eq))))

def box36647_12_gram80 : Tree 11 := .close 36 0x721071547083749280929072874282a68654725470838273749287429041804185a682a681a6986486549254725491544051502185a67495a2654265a16521659564865461546152
private theorem box36647_12_gram80_checked : box36647_12_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram79_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram80_run (by decide +kernel)

private def box36647_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram79_right.bind (run row36647Orientation.signs 8 0x7210715470837492807287427451712082a68654725471547083827374928742804185a682a681a68654925472544051502185a67495a2654265a16521659564865461546152))).map Grid.toRows)
private def box36647_12_gram81_run0 : Option (Grid 11) := box36647_12_gram81_run0Rows.map Grid.ofRows
private theorem box36647_12_gram81_run0_eq : (box36647_12_gram79_right.bind (run row36647Orientation.signs 8 0x7210715470837492807287427451712082a68654725471547083827374928742804185a682a681a68654925472544051502185a67495a2654265a16521659564865461546152)) = box36647_12_gram81_run0 := by decide +kernel

private def box36647_12_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram81_run0.bind (run row36647Orientation.signs 8 0x7210715470837492807287427451712082a68654725471547083827374928742804185a682a681a68654925472544051502185a67495))).map Grid.toRows)
private def box36647_12_gram81_run8 : Option (Grid 11) := box36647_12_gram81_run8Rows.map Grid.ofRows
private theorem box36647_12_gram81_run8_eq : (box36647_12_gram81_run0.bind (run row36647Orientation.signs 8 0x7210715470837492807287427451712082a68654725471547083827374928742804185a682a681a68654925472544051502185a67495)) = box36647_12_gram81_run8 := by decide +kernel

private def box36647_12_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram81_run8.bind (run row36647Orientation.signs 8 0x7210715470837492807287427451712082a68654725471547083827374928742804185a682a6))).map Grid.toRows)
private def box36647_12_gram81_run16 : Option (Grid 11) := box36647_12_gram81_run16Rows.map Grid.ofRows
private theorem box36647_12_gram81_run16_eq : (box36647_12_gram81_run8.bind (run row36647Orientation.signs 8 0x7210715470837492807287427451712082a68654725471547083827374928742804185a682a6)) = box36647_12_gram81_run16 := by decide +kernel

private def box36647_12_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram81_run16.bind (run row36647Orientation.signs 8 0x7210715470837492807287427451712082a686547254))).map Grid.toRows)
private def box36647_12_gram81_run24 : Option (Grid 11) := box36647_12_gram81_run24Rows.map Grid.ofRows
private theorem box36647_12_gram81_run24_eq : (box36647_12_gram81_run16.bind (run row36647Orientation.signs 8 0x7210715470837492807287427451712082a686547254)) = box36647_12_gram81_run24 := by decide +kernel

private def box36647_12_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram81_run24.bind (run row36647Orientation.signs 3 0x721071547083))).map Grid.toRows)
private def box36647_12_gram81_run32 : Option (Grid 11) := box36647_12_gram81_run32Rows.map Grid.ofRows
private theorem box36647_12_gram81_run32_eq : (box36647_12_gram81_run24.bind (run row36647Orientation.signs 3 0x721071547083)) = box36647_12_gram81_run32 := by decide +kernel

private theorem box36647_12_gram81_run : box36647_12_gram79_right.bind (run row36647Orientation.signs 35 0x7210715470837492807287427451712082a68654725471547083827374928742804185a682a681a68654925472544051502185a67495a2654265a16521659564865461546152) = box36647_12_gram81_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x7210715470837492807287427451712082a68654725471547083827374928742804185a682a681a68654925472544051502185a67495a2654265a16521659564865461546152 box36647_12_gram81_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x7210715470837492807287427451712082a68654725471547083827374928742804185a682a681a68654925472544051502185a67495 box36647_12_gram81_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x7210715470837492807287427451712082a68654725471547083827374928742804185a682a6 box36647_12_gram81_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x7210715470837492807287427451712082a686547254 box36647_12_gram81_run24_eq (box36647_12_gram81_run32_eq))))

def box36647_12_gram81 : Tree 11 := .close 35 0x7210715470837492807287427451712082a68654725471547083827374928742804185a682a681a68654925472544051502185a67495a2654265a16521659564865461546152
private theorem box36647_12_gram81_checked : box36647_12_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram79_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram81_run (by decide +kernel)

def box36647_12_gram79 : Tree 11 := .split 3 0x85a686a4a465 5 6 (87961694398547) box36647_12_gram80 box36647_12_gram81
private theorem box36647_12_gram79_checked : box36647_12_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram75_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram79_run box36647_12_gram79_left_eq box36647_12_gram79_right_eq box36647_12_gram80_checked box36647_12_gram81_checked

def box36647_12_gram75 : Tree 11 := .split 2 0x42654251 4 6 (-187378836967209) box36647_12_gram76 box36647_12_gram79
private theorem box36647_12_gram75_checked : box36647_12_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram74_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram75_run box36647_12_gram75_left_eq box36647_12_gram75_right_eq box36647_12_gram76_checked box36647_12_gram79_checked

private def box36647_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram74_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_12_gram82_run0 : Option (Grid 11) := box36647_12_gram82_run0Rows.map Grid.ofRows
private theorem box36647_12_gram82_run0_eq : (box36647_12_gram74_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_12_gram82_run0 := by decide +kernel

private theorem box36647_12_gram82_run : box36647_12_gram74_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_12_gram82_run0 :=
  box36647_12_gram82_run0_eq

private def box36647_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram82_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram82_left : Option (Grid 11) := box36647_12_gram82_leftRows.map Grid.ofRows
private theorem box36647_12_gram82_left_eq : splitChild? row36647Orientation.signs box36647_12_gram82_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram82_left := by decide +kernel

private def box36647_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram82_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram82_right : Option (Grid 11) := box36647_12_gram82_rightRows.map Grid.ofRows
private theorem box36647_12_gram82_right_eq : splitChild? row36647Orientation.signs box36647_12_gram82_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram82_right := by decide +kernel

private def box36647_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram82_left.bind (run row36647Orientation.signs 6 0x85a6865485a686a4a4658694))).map Grid.toRows)
private def box36647_12_gram83_run0 : Option (Grid 11) := box36647_12_gram83_run0Rows.map Grid.ofRows
private theorem box36647_12_gram83_run0_eq : (box36647_12_gram82_left.bind (run row36647Orientation.signs 6 0x85a6865485a686a4a4658694)) = box36647_12_gram83_run0 := by decide +kernel

private theorem box36647_12_gram83_run : box36647_12_gram82_left.bind (run row36647Orientation.signs 6 0x85a6865485a686a4a4658694) = box36647_12_gram83_run0 :=
  box36647_12_gram83_run0_eq

private def box36647_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram83_run0 0 0 5 6 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram83_left : Option (Grid 11) := box36647_12_gram83_leftRows.map Grid.ofRows
private theorem box36647_12_gram83_left_eq : splitChild? row36647Orientation.signs box36647_12_gram83_run0 0 0 5 6 (87961694398547) false = box36647_12_gram83_left := by decide +kernel

private def box36647_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram83_run0 0 0 5 6 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram83_right : Option (Grid 11) := box36647_12_gram83_rightRows.map Grid.ofRows
private theorem box36647_12_gram83_right_eq : splitChild? row36647Orientation.signs box36647_12_gram83_run0 0 0 5 6 (87961694398547) true = box36647_12_gram83_right := by decide +kernel

private def box36647_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram83_left.bind (run row36647Orientation.signs 8 0x9574745171207154708374928742804172548154749285a68654925472544051502185a682a642a681a67495a465a2654265a165216595648564865461546152))).map Grid.toRows)
private def box36647_12_gram84_run0 : Option (Grid 11) := box36647_12_gram84_run0Rows.map Grid.ofRows
private theorem box36647_12_gram84_run0_eq : (box36647_12_gram83_left.bind (run row36647Orientation.signs 8 0x9574745171207154708374928742804172548154749285a68654925472544051502185a682a642a681a67495a465a2654265a165216595648564865461546152)) = box36647_12_gram84_run0 := by decide +kernel

private def box36647_12_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram84_run0.bind (run row36647Orientation.signs 8 0x9574745171207154708374928742804172548154749285a68654925472544051502185a682a642a681a67495a465a265))).map Grid.toRows)
private def box36647_12_gram84_run8 : Option (Grid 11) := box36647_12_gram84_run8Rows.map Grid.ofRows
private theorem box36647_12_gram84_run8_eq : (box36647_12_gram84_run0.bind (run row36647Orientation.signs 8 0x9574745171207154708374928742804172548154749285a68654925472544051502185a682a642a681a67495a465a265)) = box36647_12_gram84_run8 := by decide +kernel

private def box36647_12_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram84_run8.bind (run row36647Orientation.signs 8 0x9574745171207154708374928742804172548154749285a68654925472544051))).map Grid.toRows)
private def box36647_12_gram84_run16 : Option (Grid 11) := box36647_12_gram84_run16Rows.map Grid.ofRows
private theorem box36647_12_gram84_run16_eq : (box36647_12_gram84_run8.bind (run row36647Orientation.signs 8 0x9574745171207154708374928742804172548154749285a68654925472544051)) = box36647_12_gram84_run16 := by decide +kernel

private def box36647_12_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram84_run16.bind (run row36647Orientation.signs 8 0x95747451712071547083749287428041))).map Grid.toRows)
private def box36647_12_gram84_run24 : Option (Grid 11) := box36647_12_gram84_run24Rows.map Grid.ofRows
private theorem box36647_12_gram84_run24_eq : (box36647_12_gram84_run16.bind (run row36647Orientation.signs 8 0x95747451712071547083749287428041)) = box36647_12_gram84_run24 := by decide +kernel

private theorem box36647_12_gram84_run : box36647_12_gram83_left.bind (run row36647Orientation.signs 32 0x9574745171207154708374928742804172548154749285a68654925472544051502185a682a642a681a67495a465a2654265a165216595648564865461546152) = box36647_12_gram84_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x9574745171207154708374928742804172548154749285a68654925472544051502185a682a642a681a67495a465a2654265a165216595648564865461546152 box36647_12_gram84_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x9574745171207154708374928742804172548154749285a68654925472544051502185a682a642a681a67495a465a265 box36647_12_gram84_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x9574745171207154708374928742804172548154749285a68654925472544051 box36647_12_gram84_run16_eq (box36647_12_gram84_run24_eq)))

def box36647_12_gram84 : Tree 11 := .close 32 0x9574745171207154708374928742804172548154749285a68654925472544051502185a682a642a681a67495a465a2654265a165216595648564865461546152
private theorem box36647_12_gram84_checked : box36647_12_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram83_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram84_run (by decide +kernel)

private def box36647_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram83_right.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a68654815485a686548742405185a682a6865485a6865492547254502143a885a642a681a67495a465a265a1652165956486546154))).map Grid.toRows)
private def box36647_12_gram85_run0 : Option (Grid 11) := box36647_12_gram85_run0Rows.map Grid.ofRows
private theorem box36647_12_gram85_run0_eq : (box36647_12_gram83_right.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a68654815485a686548742405185a682a6865485a6865492547254502143a885a642a681a67495a465a265a1652165956486546154)) = box36647_12_gram85_run0 := by decide +kernel

private def box36647_12_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram85_run0.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a68654815485a686548742405185a682a6865485a6865492547254502143a885a642a681a6))).map Grid.toRows)
private def box36647_12_gram85_run8 : Option (Grid 11) := box36647_12_gram85_run8Rows.map Grid.ofRows
private theorem box36647_12_gram85_run8_eq : (box36647_12_gram85_run0.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a68654815485a686548742405185a682a6865485a6865492547254502143a885a642a681a6)) = box36647_12_gram85_run8 := by decide +kernel

private def box36647_12_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram85_run8.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a68654815485a686548742405185a682a6865485a6))).map Grid.toRows)
private def box36647_12_gram85_run16 : Option (Grid 11) := box36647_12_gram85_run16Rows.map Grid.ofRows
private theorem box36647_12_gram85_run16_eq : (box36647_12_gram85_run8.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a68654815485a686548742405185a682a6865485a6)) = box36647_12_gram85_run16 := by decide +kernel

private def box36647_12_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram85_run16.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a686548154))).map Grid.toRows)
private def box36647_12_gram85_run24 : Option (Grid 11) := box36647_12_gram85_run24Rows.map Grid.ofRows
private theorem box36647_12_gram85_run24_eq : (box36647_12_gram85_run16.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a686548154)) = box36647_12_gram85_run24 := by decide +kernel

private def box36647_12_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram85_run24.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a6))).map Grid.toRows)
private def box36647_12_gram85_run32 : Option (Grid 11) := box36647_12_gram85_run32Rows.map Grid.ofRows
private theorem box36647_12_gram85_run32_eq : (box36647_12_gram85_run24.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a6)) = box36647_12_gram85_run32 := by decide +kernel

private def box36647_12_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram85_run32.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385986486548154708353979385539785a6))).map Grid.toRows)
private def box36647_12_gram85_run40 : Option (Grid 11) := box36647_12_gram85_run40Rows.map Grid.ofRows
private theorem box36647_12_gram85_run40_eq : (box36647_12_gram85_run32.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385986486548154708353979385539785a6)) = box36647_12_gram85_run40 := by decide +kernel

private def box36647_12_gram85_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram85_run40.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385))).map Grid.toRows)
private def box36647_12_gram85_run48 : Option (Grid 11) := box36647_12_gram85_run48Rows.map Grid.ofRows
private theorem box36647_12_gram85_run48_eq : (box36647_12_gram85_run40.bind (run row36647Orientation.signs 8 0x539782a693855397938553979385539785a69385)) = box36647_12_gram85_run48 := by decide +kernel

private def box36647_12_gram85_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram85_run48.bind (run row36647Orientation.signs 2 0x539782a6))).map Grid.toRows)
private def box36647_12_gram85_run56 : Option (Grid 11) := box36647_12_gram85_run56Rows.map Grid.ofRows
private theorem box36647_12_gram85_run56_eq : (box36647_12_gram85_run48.bind (run row36647Orientation.signs 2 0x539782a6)) = box36647_12_gram85_run56 := by decide +kernel

private theorem box36647_12_gram85_run : box36647_12_gram83_right.bind (run row36647Orientation.signs 58 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a68654815485a686548742405185a682a6865485a6865492547254502143a885a642a681a67495a465a265a1652165956486546154) = box36647_12_gram85_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a68654815485a686548742405185a682a6865485a6865492547254502143a885a642a681a67495a465a265a1652165956486546154 box36647_12_gram85_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a68654815485a686548742405185a682a6865485a6865492547254502143a885a642a681a6 box36647_12_gram85_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a68654815485a686548742405185a682a6865485a6 box36647_12_gram85_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a686548154 box36647_12_gram85_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a6 box36647_12_gram85_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x539782a693855397938553979385539785a69385986486548154708353979385539785a6 box36647_12_gram85_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x539782a693855397938553979385539785a69385 box36647_12_gram85_run48_eq (box36647_12_gram85_run56_eq)))))))

private def box36647_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram85_run56 0 0 4 5 (44466694524758) false).map Grid.toRows)
private def box36647_12_gram85_left : Option (Grid 11) := box36647_12_gram85_leftRows.map Grid.ofRows
private theorem box36647_12_gram85_left_eq : splitChild? row36647Orientation.signs box36647_12_gram85_run56 0 0 4 5 (44466694524758) false = box36647_12_gram85_left := by decide +kernel

private def box36647_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram85_run56 0 0 4 5 (44466694524758) true).map Grid.toRows)
private def box36647_12_gram85_right : Option (Grid 11) := box36647_12_gram85_rightRows.map Grid.ofRows
private theorem box36647_12_gram85_right_eq : splitChild? row36647Orientation.signs box36647_12_gram85_run56 0 0 4 5 (44466694524758) true = box36647_12_gram85_right := by decide +kernel

private def box36647_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram85_left.bind (run row36647Orientation.signs 8 0x312032103197937591849354325491548154715431542154534274327120539785a6749593854385426598649564856486547254215470838742425180413270))).map Grid.toRows)
private def box36647_12_gram86_run0 : Option (Grid 11) := box36647_12_gram86_run0Rows.map Grid.ofRows
private theorem box36647_12_gram86_run0_eq : (box36647_12_gram85_left.bind (run row36647Orientation.signs 8 0x312032103197937591849354325491548154715431542154534274327120539785a6749593854385426598649564856486547254215470838742425180413270)) = box36647_12_gram86_run0 := by decide +kernel

private def box36647_12_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram86_run0.bind (run row36647Orientation.signs 8 0x312032103197937591849354325491548154715431542154534274327120539785a67495938543854265986495648564))).map Grid.toRows)
private def box36647_12_gram86_run8 : Option (Grid 11) := box36647_12_gram86_run8Rows.map Grid.ofRows
private theorem box36647_12_gram86_run8_eq : (box36647_12_gram86_run0.bind (run row36647Orientation.signs 8 0x312032103197937591849354325491548154715431542154534274327120539785a67495938543854265986495648564)) = box36647_12_gram86_run8 := by decide +kernel

private def box36647_12_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram86_run8.bind (run row36647Orientation.signs 8 0x3120321031979375918493543254915481547154315421545342743271205397))).map Grid.toRows)
private def box36647_12_gram86_run16 : Option (Grid 11) := box36647_12_gram86_run16Rows.map Grid.ofRows
private theorem box36647_12_gram86_run16_eq : (box36647_12_gram86_run8.bind (run row36647Orientation.signs 8 0x3120321031979375918493543254915481547154315421545342743271205397)) = box36647_12_gram86_run16 := by decide +kernel

private def box36647_12_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram86_run16.bind (run row36647Orientation.signs 8 0x31203210319793759184935432549154))).map Grid.toRows)
private def box36647_12_gram86_run24 : Option (Grid 11) := box36647_12_gram86_run24Rows.map Grid.ofRows
private theorem box36647_12_gram86_run24_eq : (box36647_12_gram86_run16.bind (run row36647Orientation.signs 8 0x31203210319793759184935432549154)) = box36647_12_gram86_run24 := by decide +kernel

private theorem box36647_12_gram86_run : box36647_12_gram85_left.bind (run row36647Orientation.signs 32 0x312032103197937591849354325491548154715431542154534274327120539785a6749593854385426598649564856486547254215470838742425180413270) = box36647_12_gram86_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x312032103197937591849354325491548154715431542154534274327120539785a6749593854385426598649564856486547254215470838742425180413270 box36647_12_gram86_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x312032103197937591849354325491548154715431542154534274327120539785a67495938543854265986495648564 box36647_12_gram86_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x3120321031979375918493543254915481547154315421545342743271205397 box36647_12_gram86_run16_eq (box36647_12_gram86_run24_eq)))

def box36647_12_gram86 : Tree 11 := .close 32 0x312032103197937591849354325491548154715431542154534274327120539785a6749593854385426598649564856486547254215470838742425180413270
private theorem box36647_12_gram86_checked : box36647_12_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram85_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram86_run (by decide +kernel)

private def box36647_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram85_right.bind (run row36647Orientation.signs 8 0x5431435031205397935432545342408150215397938543854265216581949564915481546154))).map Grid.toRows)
private def box36647_12_gram87_run0 : Option (Grid 11) := box36647_12_gram87_run0Rows.map Grid.ofRows
private theorem box36647_12_gram87_run0_eq : (box36647_12_gram85_right.bind (run row36647Orientation.signs 8 0x5431435031205397935432545342408150215397938543854265216581949564915481546154)) = box36647_12_gram87_run0 := by decide +kernel

private def box36647_12_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram87_run0.bind (run row36647Orientation.signs 8 0x54314350312053979354325453424081502153979385))).map Grid.toRows)
private def box36647_12_gram87_run8 : Option (Grid 11) := box36647_12_gram87_run8Rows.map Grid.ofRows
private theorem box36647_12_gram87_run8_eq : (box36647_12_gram87_run0.bind (run row36647Orientation.signs 8 0x54314350312053979354325453424081502153979385)) = box36647_12_gram87_run8 := by decide +kernel

private def box36647_12_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram87_run8.bind (run row36647Orientation.signs 3 0x543143503120))).map Grid.toRows)
private def box36647_12_gram87_run16 : Option (Grid 11) := box36647_12_gram87_run16Rows.map Grid.ofRows
private theorem box36647_12_gram87_run16_eq : (box36647_12_gram87_run8.bind (run row36647Orientation.signs 3 0x543143503120)) = box36647_12_gram87_run16 := by decide +kernel

private theorem box36647_12_gram87_run : box36647_12_gram85_right.bind (run row36647Orientation.signs 19 0x5431435031205397935432545342408150215397938543854265216581949564915481546154) = box36647_12_gram87_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x5431435031205397935432545342408150215397938543854265216581949564915481546154 box36647_12_gram87_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x54314350312053979354325453424081502153979385 box36647_12_gram87_run8_eq (box36647_12_gram87_run16_eq))

def box36647_12_gram87 : Tree 11 := .close 19 0x5431435031205397935432545342408150215397938543854265216581949564915481546154
private theorem box36647_12_gram87_checked : box36647_12_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram85_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram87_run (by decide +kernel)

def box36647_12_gram85 : Tree 11 := .split 58 0x539782a693855397938553979385539785a69385986486548154708353979385539785a698648654938287428041327085a682a69864865481547083804185a68654815485a686548742405185a682a6865485a6865492547254502143a885a642a681a67495a465a265a1652165956486546154 4 5 (44466694524758) box36647_12_gram86 box36647_12_gram87
private theorem box36647_12_gram85_checked : box36647_12_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram83_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram85_run box36647_12_gram85_left_eq box36647_12_gram85_right_eq box36647_12_gram86_checked box36647_12_gram87_checked

def box36647_12_gram83 : Tree 11 := .split 6 0x85a6865485a686a4a4658694 5 6 (87961694398547) box36647_12_gram84 box36647_12_gram85
private theorem box36647_12_gram83_checked : box36647_12_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram82_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram83_run box36647_12_gram83_left_eq box36647_12_gram83_right_eq box36647_12_gram84_checked box36647_12_gram85_checked

private def box36647_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram82_right.bind (run row36647Orientation.signs 3 0x502121656154))).map Grid.toRows)
private def box36647_12_gram88_run0 : Option (Grid 11) := box36647_12_gram88_run0Rows.map Grid.ofRows
private theorem box36647_12_gram88_run0_eq : (box36647_12_gram82_right.bind (run row36647Orientation.signs 3 0x502121656154)) = box36647_12_gram88_run0 := by decide +kernel

private theorem box36647_12_gram88_run : box36647_12_gram82_right.bind (run row36647Orientation.signs 3 0x502121656154) = box36647_12_gram88_run0 :=
  box36647_12_gram88_run0_eq

private def box36647_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram88_run0 0 0 5 6 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram88_left : Option (Grid 11) := box36647_12_gram88_leftRows.map Grid.ofRows
private theorem box36647_12_gram88_left_eq : splitChild? row36647Orientation.signs box36647_12_gram88_run0 0 0 5 6 (87961694398547) false = box36647_12_gram88_left := by decide +kernel

private def box36647_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram88_run0 0 0 5 6 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram88_right : Option (Grid 11) := box36647_12_gram88_rightRows.map Grid.ofRows
private theorem box36647_12_gram88_right_eq : splitChild? row36647Orientation.signs box36647_12_gram88_run0 0 0 5 6 (87961694398547) true = box36647_12_gram88_right := by decide +kernel

private def box36647_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram88_left.bind (run row36647Orientation.signs 8 0x807380728742745170217120725471547083827374928742804182a681a686a492547254405150217495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_12_gram89_run0 : Option (Grid 11) := box36647_12_gram89_run0Rows.map Grid.ofRows
private theorem box36647_12_gram89_run0_eq : (box36647_12_gram88_left.bind (run row36647Orientation.signs 8 0x807380728742745170217120725471547083827374928742804182a681a686a492547254405150217495a465a2654265a1652165956461546152)) = box36647_12_gram89_run0 := by decide +kernel

private def box36647_12_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram89_run0.bind (run row36647Orientation.signs 8 0x807380728742745170217120725471547083827374928742804182a681a686a492547254405150217495))).map Grid.toRows)
private def box36647_12_gram89_run8 : Option (Grid 11) := box36647_12_gram89_run8Rows.map Grid.ofRows
private theorem box36647_12_gram89_run8_eq : (box36647_12_gram89_run0.bind (run row36647Orientation.signs 8 0x807380728742745170217120725471547083827374928742804182a681a686a492547254405150217495)) = box36647_12_gram89_run8 := by decide +kernel

private def box36647_12_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram89_run8.bind (run row36647Orientation.signs 8 0x8073807287427451702171207254715470838273749287428041))).map Grid.toRows)
private def box36647_12_gram89_run16 : Option (Grid 11) := box36647_12_gram89_run16Rows.map Grid.ofRows
private theorem box36647_12_gram89_run16_eq : (box36647_12_gram89_run8.bind (run row36647Orientation.signs 8 0x8073807287427451702171207254715470838273749287428041)) = box36647_12_gram89_run16 := by decide +kernel

private def box36647_12_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram89_run16.bind (run row36647Orientation.signs 5 0x80738072874274517021))).map Grid.toRows)
private def box36647_12_gram89_run24 : Option (Grid 11) := box36647_12_gram89_run24Rows.map Grid.ofRows
private theorem box36647_12_gram89_run24_eq : (box36647_12_gram89_run16.bind (run row36647Orientation.signs 5 0x80738072874274517021)) = box36647_12_gram89_run24 := by decide +kernel

private theorem box36647_12_gram89_run : box36647_12_gram88_left.bind (run row36647Orientation.signs 29 0x807380728742745170217120725471547083827374928742804182a681a686a492547254405150217495a465a2654265a1652165956461546152) = box36647_12_gram89_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x807380728742745170217120725471547083827374928742804182a681a686a492547254405150217495a465a2654265a1652165956461546152 box36647_12_gram89_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x807380728742745170217120725471547083827374928742804182a681a686a492547254405150217495 box36647_12_gram89_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x8073807287427451702171207254715470838273749287428041 box36647_12_gram89_run16_eq (box36647_12_gram89_run24_eq)))

def box36647_12_gram89 : Tree 11 := .close 29 0x807380728742745170217120725471547083827374928742804182a681a686a492547254405150217495a465a2654265a1652165956461546152
private theorem box36647_12_gram89_checked : box36647_12_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram89_run (by decide +kernel)

private def box36647_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram88_right.bind (run row36647Orientation.signs 8 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041804182a642a681a686a4925472549154a4524051a021502121a67495a465a2654265a1659564916461546152a0525061))).map Grid.toRows)
private def box36647_12_gram90_run0 : Option (Grid 11) := box36647_12_gram90_run0Rows.map Grid.ofRows
private theorem box36647_12_gram90_run0_eq : (box36647_12_gram88_right.bind (run row36647Orientation.signs 8 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041804182a642a681a686a4925472549154a4524051a021502121a67495a465a2654265a1659564916461546152a0525061)) = box36647_12_gram90_run0 := by decide +kernel

private def box36647_12_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram90_run0.bind (run row36647Orientation.signs 8 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041804182a642a681a686a4925472549154a4524051a021502121a67495a465a265))).map Grid.toRows)
private def box36647_12_gram90_run8 : Option (Grid 11) := box36647_12_gram90_run8Rows.map Grid.ofRows
private theorem box36647_12_gram90_run8_eq : (box36647_12_gram90_run0.bind (run row36647Orientation.signs 8 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041804182a642a681a686a4925472549154a4524051a021502121a67495a465a265)) = box36647_12_gram90_run8 := by decide +kernel

private def box36647_12_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram90_run8.bind (run row36647Orientation.signs 8 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041804182a642a681a686a4925472549154))).map Grid.toRows)
private def box36647_12_gram90_run16 : Option (Grid 11) := box36647_12_gram90_run16Rows.map Grid.ofRows
private theorem box36647_12_gram90_run16_eq : (box36647_12_gram90_run8.bind (run row36647Orientation.signs 8 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041804182a642a681a686a4925472549154)) = box36647_12_gram90_run16 := by decide +kernel

private def box36647_12_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram90_run16.bind (run row36647Orientation.signs 8 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041))).map Grid.toRows)
private def box36647_12_gram90_run24 : Option (Grid 11) := box36647_12_gram90_run24Rows.map Grid.ofRows
private theorem box36647_12_gram90_run24_eq : (box36647_12_gram90_run16.bind (run row36647Orientation.signs 8 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041)) = box36647_12_gram90_run24 := by decide +kernel

private def box36647_12_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram90_run24.bind (run row36647Orientation.signs 8 0x70547083807374928072407287427042745140517120))).map Grid.toRows)
private def box36647_12_gram90_run32 : Option (Grid 11) := box36647_12_gram90_run32Rows.map Grid.ofRows
private theorem box36647_12_gram90_run32_eq : (box36647_12_gram90_run24.bind (run row36647Orientation.signs 8 0x70547083807374928072407287427042745140517120)) = box36647_12_gram90_run32 := by decide +kernel

private def box36647_12_gram90_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram90_run32.bind (run row36647Orientation.signs 3 0x705470838073))).map Grid.toRows)
private def box36647_12_gram90_run40 : Option (Grid 11) := box36647_12_gram90_run40Rows.map Grid.ofRows
private theorem box36647_12_gram90_run40_eq : (box36647_12_gram90_run32.bind (run row36647Orientation.signs 3 0x705470838073)) = box36647_12_gram90_run40 := by decide +kernel

private theorem box36647_12_gram90_run : box36647_12_gram88_right.bind (run row36647Orientation.signs 43 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041804182a642a681a686a4925472549154a4524051a021502121a67495a465a2654265a1659564916461546152a0525061) = box36647_12_gram90_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041804182a642a681a686a4925472549154a4524051a021502121a67495a465a2654265a1659564916461546152a0525061 box36647_12_gram90_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041804182a642a681a686a4925472549154a4524051a021502121a67495a465a265 box36647_12_gram90_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041804182a642a681a686a4925472549154 box36647_12_gram90_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041 box36647_12_gram90_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x70547083807374928072407287427042745140517120 box36647_12_gram90_run32_eq (box36647_12_gram90_run40_eq)))))

def box36647_12_gram90 : Tree 11 := .close 43 0x7054708380737492807240728742704274514051712050977254708382737492874290a19041804182a642a681a686a4925472549154a4524051a021502121a67495a465a2654265a1659564916461546152a0525061
private theorem box36647_12_gram90_checked : box36647_12_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram90_run (by decide +kernel)

def box36647_12_gram88 : Tree 11 := .split 3 0x502121656154 5 6 (87961694398547) box36647_12_gram89 box36647_12_gram90
private theorem box36647_12_gram88_checked : box36647_12_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram82_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram88_run box36647_12_gram88_left_eq box36647_12_gram88_right_eq box36647_12_gram89_checked box36647_12_gram90_checked

def box36647_12_gram82 : Tree 11 := .split 1 0x4251 4 6 (-187378836967209) box36647_12_gram83 box36647_12_gram88
private theorem box36647_12_gram82_checked : box36647_12_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram74_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram82_run box36647_12_gram82_left_eq box36647_12_gram82_right_eq box36647_12_gram83_checked box36647_12_gram88_checked

def box36647_12_gram74 : Tree 11 := .split 2 0x21656152 4 5 (38253123114217) box36647_12_gram75 box36647_12_gram82
theorem box36647_12_gram74_checked : box36647_12_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram74_run box36647_12_gram74_left_eq box36647_12_gram74_right_eq box36647_12_gram75_checked box36647_12_gram82_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

/-! # Gram checks for row 23072 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram27_left.bind (run row23072Orientation.signs 24 0x213071203210a1646490213040616490321061b5605286712130712065107053703261b0321061b57385b05121505310))).map Grid.toRows)
private def box23072_12_gram28_run0 : Option (Grid 12) := box23072_12_gram28_run0Rows.map Grid.ofRows
private theorem box23072_12_gram28_run0_eq : (box23072_12_gram27_left.bind (run row23072Orientation.signs 24 0x213071203210a1646490213040616490321061b5605286712130712065107053703261b0321061b57385b05121505310)) = box23072_12_gram28_run0 := by decide +kernel

private theorem box23072_12_gram28_run : box23072_12_gram27_left.bind (run row23072Orientation.signs 24 0x213071203210a1646490213040616490321061b5605286712130712065107053703261b0321061b57385b05121505310) = box23072_12_gram28_run0 :=
  box23072_12_gram28_run0_eq

private def box23072_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram28_run0 0 0 1 11 (104065979444148) false).map Grid.toRows)
private def box23072_12_gram28_left : Option (Grid 12) := box23072_12_gram28_leftRows.map Grid.ofRows
private theorem box23072_12_gram28_left_eq : splitChild? row23072Orientation.signs box23072_12_gram28_run0 0 0 1 11 (104065979444148) false = box23072_12_gram28_left := by decide +kernel

private def box23072_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram28_run0 0 0 1 11 (104065979444148) true).map Grid.toRows)
private def box23072_12_gram28_right : Option (Grid 12) := box23072_12_gram28_rightRows.map Grid.ofRows
private theorem box23072_12_gram28_right_eq : splitChild? row23072Orientation.signs box23072_12_gram28_run0 0 0 1 11 (104065979444148) true = box23072_12_gram28_right := by decide +kernel

private def box23072_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram28_left.bind (run row23072Orientation.signs 15 0xa164a8b1a5b140616490a1b8b7a8a164a8b1a861406161b061b586b1b051))).map Grid.toRows)
private def box23072_12_gram29_run0 : Option (Grid 12) := box23072_12_gram29_run0Rows.map Grid.ofRows
private theorem box23072_12_gram29_run0_eq : (box23072_12_gram28_left.bind (run row23072Orientation.signs 15 0xa164a8b1a5b140616490a1b8b7a8a164a8b1a861406161b061b586b1b051)) = box23072_12_gram29_run0 := by decide +kernel

private theorem box23072_12_gram29_run : box23072_12_gram28_left.bind (run row23072Orientation.signs 15 0xa164a8b1a5b140616490a1b8b7a8a164a8b1a861406161b061b586b1b051) = box23072_12_gram29_run0 :=
  box23072_12_gram29_run0_eq

private def box23072_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram29_run0 0 0 0 5 (176368198323610) false).map Grid.toRows)
private def box23072_12_gram29_left : Option (Grid 12) := box23072_12_gram29_leftRows.map Grid.ofRows
private theorem box23072_12_gram29_left_eq : splitChild? row23072Orientation.signs box23072_12_gram29_run0 0 0 0 5 (176368198323610) false = box23072_12_gram29_left := by decide +kernel

private def box23072_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram29_run0 0 0 0 5 (176368198323610) true).map Grid.toRows)
private def box23072_12_gram29_right : Option (Grid 12) := box23072_12_gram29_rightRows.map Grid.ofRows
private theorem box23072_12_gram29_right_eq : splitChild? row23072Orientation.signs box23072_12_gram29_run0 0 0 0 5 (176368198323610) true = box23072_12_gram29_right := by decide +kernel

private def box23072_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram29_left.bind (run row23072Orientation.signs 32 0x906490a364a2a672a072a2b142b176a1b2a1a2714061b251a321a9b0a6b0b4a0b4906490a94021307120321071baa3b8a287a964a164a0648253a072b732a2b1b7a14061b251b321a6b061b06490b96021307120321082a7a28773858253a07260527132a2b1b261a261b351b251b051a051325021505310))).map Grid.toRows)
private def box23072_12_gram30_run0 : Option (Grid 12) := box23072_12_gram30_run0Rows.map Grid.ofRows
private theorem box23072_12_gram30_run0_eq : (box23072_12_gram29_left.bind (run row23072Orientation.signs 32 0x906490a364a2a672a072a2b142b176a1b2a1a2714061b251a321a9b0a6b0b4a0b4906490a94021307120321071baa3b8a287a964a164a0648253a072b732a2b1b7a14061b251b321a6b061b06490b96021307120321082a7a28773858253a07260527132a2b1b261a261b351b251b051a051325021505310)) = box23072_12_gram30_run0 := by decide +kernel

private def box23072_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram30_run0.bind (run row23072Orientation.signs 28 0x906490a364a2a672a072a2b142b176a1b2a1a2714061b251a321a9b0a6b0b4a0b4906490a94021307120321071baa3b8a287a964a164a064))).map Grid.toRows)
private def box23072_12_gram30_run32 : Option (Grid 12) := box23072_12_gram30_run32Rows.map Grid.ofRows
private theorem box23072_12_gram30_run32_eq : (box23072_12_gram30_run0.bind (run row23072Orientation.signs 28 0x906490a364a2a672a072a2b142b176a1b2a1a2714061b251a321a9b0a6b0b4a0b4906490a94021307120321071baa3b8a287a964a164a064)) = box23072_12_gram30_run32 := by decide +kernel

private theorem box23072_12_gram30_run : box23072_12_gram29_left.bind (run row23072Orientation.signs 60 0x906490a364a2a672a072a2b142b176a1b2a1a2714061b251a321a9b0a6b0b4a0b4906490a94021307120321071baa3b8a287a964a164a0648253a072b732a2b1b7a14061b251b321a6b061b06490b96021307120321082a7a28773858253a07260527132a2b1b261a261b351b251b051a051325021505310) = box23072_12_gram30_run32 :=
  run_from_eq row23072Orientation.signs 32 28 0x906490a364a2a672a072a2b142b176a1b2a1a2714061b251a321a9b0a6b0b4a0b4906490a94021307120321071baa3b8a287a964a164a0648253a072b732a2b1b7a14061b251b321a6b061b06490b96021307120321082a7a28773858253a07260527132a2b1b261a261b351b251b051a051325021505310 box23072_12_gram30_run0_eq (box23072_12_gram30_run32_eq)

def box23072_12_gram30 : Tree 12 := .close 60 0x906490a364a2a672a072a2b142b176a1b2a1a2714061b251a321a9b0a6b0b4a0b4906490a94021307120321071baa3b8a287a964a164a0648253a072b732a2b1b7a14061b251b321a6b061b06490b96021307120321082a7a28773858253a07260527132a2b1b261a261b351b251b051a051325021505310
private theorem box23072_12_gram30_checked : box23072_12_gram30.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram30_run (by decide +kernel)

private def box23072_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram29_right.bind (run row23072Orientation.signs 14 0xa1648461b49064907120321084ba86b1b96021303210b05121505310))).map Grid.toRows)
private def box23072_12_gram31_run0 : Option (Grid 12) := box23072_12_gram31_run0Rows.map Grid.ofRows
private theorem box23072_12_gram31_run0_eq : (box23072_12_gram29_right.bind (run row23072Orientation.signs 14 0xa1648461b49064907120321084ba86b1b96021303210b05121505310)) = box23072_12_gram31_run0 := by decide +kernel

private theorem box23072_12_gram31_run : box23072_12_gram29_right.bind (run row23072Orientation.signs 14 0xa1648461b49064907120321084ba86b1b96021303210b05121505310) = box23072_12_gram31_run0 :=
  box23072_12_gram31_run0_eq

private def box23072_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram31_run0 0 0 1 11 (98531849589884) false).map Grid.toRows)
private def box23072_12_gram31_left : Option (Grid 12) := box23072_12_gram31_leftRows.map Grid.ofRows
private theorem box23072_12_gram31_left_eq : splitChild? row23072Orientation.signs box23072_12_gram31_run0 0 0 1 11 (98531849589884) false = box23072_12_gram31_left := by decide +kernel

private def box23072_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram31_run0 0 0 1 11 (98531849589884) true).map Grid.toRows)
private def box23072_12_gram31_right : Option (Grid 12) := box23072_12_gram31_rightRows.map Grid.ofRows
private theorem box23072_12_gram31_right_eq : splitChild? row23072Orientation.signs box23072_12_gram31_run0 0 0 1 11 (98531849589884) true = box23072_12_gram31_right := by decide +kernel

private def box23072_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram31_left.bind (run row23072Orientation.signs 32 0xa271a231213071203210a3b8a1b871a821a7a287a1b481b471a4a164a854a2538253a5b185b184b174b154b1b781b481a321b4906490b960b31084ba74ba81baa3b8a1b8a587a2878253a8b185b184b140b1b7a1b4a1b781b351b051))).map Grid.toRows)
private def box23072_12_gram32_run0 : Option (Grid 12) := box23072_12_gram32_run0Rows.map Grid.ofRows
private theorem box23072_12_gram32_run0_eq : (box23072_12_gram31_left.bind (run row23072Orientation.signs 32 0xa271a231213071203210a3b8a1b871a821a7a287a1b481b471a4a164a854a2538253a5b185b184b174b154b1b781b481a321b4906490b960b31084ba74ba81baa3b8a1b8a587a2878253a8b185b184b140b1b7a1b4a1b781b351b051)) = box23072_12_gram32_run0 := by decide +kernel

private def box23072_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram32_run0.bind (run row23072Orientation.signs 14 0xa271a231213071203210a3b8a1b871a821a7a287a1b481b471a4a164))).map Grid.toRows)
private def box23072_12_gram32_run32 : Option (Grid 12) := box23072_12_gram32_run32Rows.map Grid.ofRows
private theorem box23072_12_gram32_run32_eq : (box23072_12_gram32_run0.bind (run row23072Orientation.signs 14 0xa271a231213071203210a3b8a1b871a821a7a287a1b481b471a4a164)) = box23072_12_gram32_run32 := by decide +kernel

private theorem box23072_12_gram32_run : box23072_12_gram31_left.bind (run row23072Orientation.signs 46 0xa271a231213071203210a3b8a1b871a821a7a287a1b481b471a4a164a854a2538253a5b185b184b174b154b1b781b481a321b4906490b960b31084ba74ba81baa3b8a1b8a587a2878253a8b185b184b140b1b7a1b4a1b781b351b051) = box23072_12_gram32_run32 :=
  run_from_eq row23072Orientation.signs 32 14 0xa271a231213071203210a3b8a1b871a821a7a287a1b481b471a4a164a854a2538253a5b185b184b174b154b1b781b481a321b4906490b960b31084ba74ba81baa3b8a1b8a587a2878253a8b185b184b140b1b7a1b4a1b781b351b051 box23072_12_gram32_run0_eq (box23072_12_gram32_run32_eq)

def box23072_12_gram32 : Tree 12 := .close 46 0xa271a231213071203210a3b8a1b871a821a7a287a1b481b471a4a164a854a2538253a5b185b184b174b154b1b781b481a321b4906490b960b31084ba74ba81baa3b8a1b8a587a2878253a8b185b184b140b1b7a1b4a1b781b351b051
private theorem box23072_12_gram32_checked : box23072_12_gram32.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram32_run (by decide +kernel)

private def box23072_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram31_right.bind (run row23072Orientation.signs 32 0xb0a4a07240b1b481a271b49084baa287a18771a4a164a2538253a5b185b184b174b1b7a1b4a1406161b0b4906490b96074ba81ba71baa3b8a1b861b56052a8b165b1b7814061b351b05161b0))).map Grid.toRows)
private def box23072_12_gram33_run0 : Option (Grid 12) := box23072_12_gram33_run0Rows.map Grid.ofRows
private theorem box23072_12_gram33_run0_eq : (box23072_12_gram31_right.bind (run row23072Orientation.signs 32 0xb0a4a07240b1b481a271b49084baa287a18771a4a164a2538253a5b185b184b174b1b7a1b4a1406161b0b4906490b96074ba81ba71baa3b8a1b861b56052a8b165b1b7814061b351b05161b0)) = box23072_12_gram33_run0 := by decide +kernel

private def box23072_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram33_run0.bind (run row23072Orientation.signs 6 0xb0a4a07240b1b481a271b490))).map Grid.toRows)
private def box23072_12_gram33_run32 : Option (Grid 12) := box23072_12_gram33_run32Rows.map Grid.ofRows
private theorem box23072_12_gram33_run32_eq : (box23072_12_gram33_run0.bind (run row23072Orientation.signs 6 0xb0a4a07240b1b481a271b490)) = box23072_12_gram33_run32 := by decide +kernel

private theorem box23072_12_gram33_run : box23072_12_gram31_right.bind (run row23072Orientation.signs 38 0xb0a4a07240b1b481a271b49084baa287a18771a4a164a2538253a5b185b184b174b1b7a1b4a1406161b0b4906490b96074ba81ba71baa3b8a1b861b56052a8b165b1b7814061b351b05161b0) = box23072_12_gram33_run32 :=
  run_from_eq row23072Orientation.signs 32 6 0xb0a4a07240b1b481a271b49084baa287a18771a4a164a2538253a5b185b184b174b1b7a1b4a1406161b0b4906490b96074ba81ba71baa3b8a1b861b56052a8b165b1b7814061b351b05161b0 box23072_12_gram33_run0_eq (box23072_12_gram33_run32_eq)

def box23072_12_gram33 : Tree 12 := .close 38 0xb0a4a07240b1b481a271b49084baa287a18771a4a164a2538253a5b185b184b174b1b7a1b4a1406161b0b4906490b96074ba81ba71baa3b8a1b861b56052a8b165b1b7814061b351b05161b0
private theorem box23072_12_gram33_checked : box23072_12_gram33.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram33_run (by decide +kernel)

def box23072_12_gram31 : Tree 12 := .split 14 0xa1648461b49064907120321084ba86b1b96021303210b05121505310 1 11 (98531849589884) box23072_12_gram32 box23072_12_gram33
private theorem box23072_12_gram31_checked : box23072_12_gram31.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram31_run box23072_12_gram31_left_eq box23072_12_gram31_right_eq box23072_12_gram32_checked box23072_12_gram33_checked

def box23072_12_gram29 : Tree 12 := .split 15 0xa164a8b1a5b140616490a1b8b7a8a164a8b1a861406161b061b586b1b051 0 5 (176368198323610) box23072_12_gram30 box23072_12_gram31
private theorem box23072_12_gram29_checked : box23072_12_gram29.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram29_run box23072_12_gram29_left_eq box23072_12_gram29_right_eq box23072_12_gram30_checked box23072_12_gram31_checked

private def box23072_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram28_right.bind (run row23072Orientation.signs 10 0x74bab490406161b0b96061b5b7818671a861b051))).map Grid.toRows)
private def box23072_12_gram34_run0 : Option (Grid 12) := box23072_12_gram34_run0Rows.map Grid.ofRows
private theorem box23072_12_gram34_run0_eq : (box23072_12_gram28_right.bind (run row23072Orientation.signs 10 0x74bab490406161b0b96061b5b7818671a861b051)) = box23072_12_gram34_run0 := by decide +kernel

private theorem box23072_12_gram34_run : box23072_12_gram28_right.bind (run row23072Orientation.signs 10 0x74bab490406161b0b96061b5b7818671a861b051) = box23072_12_gram34_run0 :=
  box23072_12_gram34_run0_eq

private def box23072_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram34_run0 0 0 0 5 (176368198323610) false).map Grid.toRows)
private def box23072_12_gram34_left : Option (Grid 12) := box23072_12_gram34_leftRows.map Grid.ofRows
private theorem box23072_12_gram34_left_eq : splitChild? row23072Orientation.signs box23072_12_gram34_run0 0 0 0 5 (176368198323610) false = box23072_12_gram34_left := by decide +kernel

private def box23072_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_12_gram34_run0 0 0 0 5 (176368198323610) true).map Grid.toRows)
private def box23072_12_gram34_right : Option (Grid 12) := box23072_12_gram34_rightRows.map Grid.ofRows
private theorem box23072_12_gram34_right_eq : splitChild? row23072Orientation.signs box23072_12_gram34_run0 0 0 0 5 (176368198323610) true = box23072_12_gram34_right := by decide +kernel

private def box23072_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram34_left.bind (run row23072Orientation.signs 28 0xa7617641762161b021307120321074ba71baa187a164b732b261b251b4906490b9602130b7207120321073856052b351b251b05121505310))).map Grid.toRows)
private def box23072_12_gram35_run0 : Option (Grid 12) := box23072_12_gram35_run0Rows.map Grid.ofRows
private theorem box23072_12_gram35_run0_eq : (box23072_12_gram34_left.bind (run row23072Orientation.signs 28 0xa7617641762161b021307120321074ba71baa187a164b732b261b251b4906490b9602130b7207120321073856052b351b251b05121505310)) = box23072_12_gram35_run0 := by decide +kernel

private theorem box23072_12_gram35_run : box23072_12_gram34_left.bind (run row23072Orientation.signs 28 0xa7617641762161b021307120321074ba71baa187a164b732b261b251b4906490b9602130b7207120321073856052b351b251b05121505310) = box23072_12_gram35_run0 :=
  box23072_12_gram35_run0_eq

def box23072_12_gram35 : Tree 12 := .close 28 0xa7617641762161b021307120321074ba71baa187a164b732b261b251b4906490b9602130b7207120321073856052b351b251b05121505310
private theorem box23072_12_gram35_checked : box23072_12_gram35.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram35_run (by decide +kernel)

private def box23072_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram34_right.bind (run row23072Orientation.signs 32 0xb0a4a072a271a261712071baa18771a4a164a253a5b1b7a17461b751a3517621649021307120321074baa587a18771a4a1646052a5b165b1a87174617621b490649074ba71baa187b7a4a1647164b781746140617621a3b061b0b490649021307120321074ba71baa187b7a4a1646052713265b1b781a8617461406161b0b4906490b960b460213071203210a3b87385715376a2a2b1a0b1a261b351b251b05121505310))).map Grid.toRows)
private def box23072_12_gram36_run0 : Option (Grid 12) := box23072_12_gram36_run0Rows.map Grid.ofRows
private theorem box23072_12_gram36_run0_eq : (box23072_12_gram34_right.bind (run row23072Orientation.signs 32 0xb0a4a072a271a261712071baa18771a4a164a253a5b1b7a17461b751a3517621649021307120321074baa587a18771a4a1646052a5b165b1a87174617621b490649074ba71baa187b7a4a1647164b781746140617621a3b061b0b490649021307120321074ba71baa187b7a4a1646052713265b1b781a8617461406161b0b4906490b960b460213071203210a3b87385715376a2a2b1a0b1a261b351b251b05121505310)) = box23072_12_gram36_run0 := by decide +kernel

private def box23072_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram36_run0.bind (run row23072Orientation.signs 32 0xb0a4a072a271a261712071baa18771a4a164a253a5b1b7a17461b751a3517621649021307120321074baa587a18771a4a1646052a5b165b1a87174617621b490649074ba71baa187b7a4a1647164b781746140617621a3b061b0b4906490213071203210))).map Grid.toRows)
private def box23072_12_gram36_run32 : Option (Grid 12) := box23072_12_gram36_run32Rows.map Grid.ofRows
private theorem box23072_12_gram36_run32_eq : (box23072_12_gram36_run0.bind (run row23072Orientation.signs 32 0xb0a4a072a271a261712071baa18771a4a164a253a5b1b7a17461b751a3517621649021307120321074baa587a18771a4a1646052a5b165b1a87174617621b490649074ba71baa187b7a4a1647164b781746140617621a3b061b0b4906490213071203210)) = box23072_12_gram36_run32 := by decide +kernel

private def box23072_12_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram36_run32.bind (run row23072Orientation.signs 18 0xb0a4a072a271a261712071baa18771a4a164a253a5b1b7a17461b751a351762164902130))).map Grid.toRows)
private def box23072_12_gram36_run64 : Option (Grid 12) := box23072_12_gram36_run64Rows.map Grid.ofRows
private theorem box23072_12_gram36_run64_eq : (box23072_12_gram36_run32.bind (run row23072Orientation.signs 18 0xb0a4a072a271a261712071baa18771a4a164a253a5b1b7a17461b751a351762164902130)) = box23072_12_gram36_run64 := by decide +kernel

private theorem box23072_12_gram36_run : box23072_12_gram34_right.bind (run row23072Orientation.signs 82 0xb0a4a072a271a261712071baa18771a4a164a253a5b1b7a17461b751a3517621649021307120321074baa587a18771a4a1646052a5b165b1a87174617621b490649074ba71baa187b7a4a1647164b781746140617621a3b061b0b490649021307120321074ba71baa187b7a4a1646052713265b1b781a8617461406161b0b4906490b960b460213071203210a3b87385715376a2a2b1a0b1a261b351b251b05121505310) = box23072_12_gram36_run64 :=
  run_from_eq row23072Orientation.signs 32 50 0xb0a4a072a271a261712071baa18771a4a164a253a5b1b7a17461b751a3517621649021307120321074baa587a18771a4a1646052a5b165b1a87174617621b490649074ba71baa187b7a4a1647164b781746140617621a3b061b0b490649021307120321074ba71baa187b7a4a1646052713265b1b781a8617461406161b0b4906490b960b460213071203210a3b87385715376a2a2b1a0b1a261b351b251b05121505310 box23072_12_gram36_run0_eq (run_from_eq row23072Orientation.signs 32 18 0xb0a4a072a271a261712071baa18771a4a164a253a5b1b7a17461b751a3517621649021307120321074baa587a18771a4a1646052a5b165b1a87174617621b490649074ba71baa187b7a4a1647164b781746140617621a3b061b0b4906490213071203210 box23072_12_gram36_run32_eq (box23072_12_gram36_run64_eq))

def box23072_12_gram36 : Tree 12 := .close 82 0xb0a4a072a271a261712071baa18771a4a164a253a5b1b7a17461b751a3517621649021307120321074baa587a18771a4a1646052a5b165b1a87174617621b490649074ba71baa187b7a4a1647164b781746140617621a3b061b0b490649021307120321074ba71baa187b7a4a1646052713265b1b781a8617461406161b0b4906490b960b460213071203210a3b87385715376a2a2b1a0b1a261b351b251b05121505310
private theorem box23072_12_gram36_checked : box23072_12_gram36.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box23072_12_gram36_run (by decide +kernel)

def box23072_12_gram34 : Tree 12 := .split 10 0x74bab490406161b0b96061b5b7818671a861b051 0 5 (176368198323610) box23072_12_gram35 box23072_12_gram36
private theorem box23072_12_gram34_checked : box23072_12_gram34.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box23072_12_gram34_run box23072_12_gram34_left_eq box23072_12_gram34_right_eq box23072_12_gram35_checked box23072_12_gram36_checked

def box23072_12_gram28 : Tree 12 := .split 24 0x213071203210a1646490213040616490321061b5605286712130712065107053703261b0321061b57385b05121505310 1 11 (104065979444148) box23072_12_gram29 box23072_12_gram34
theorem box23072_12_gram28_checked : box23072_12_gram28.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box23072_12_gram28_run box23072_12_gram28_left_eq box23072_12_gram28_right_eq box23072_12_gram29_checked box23072_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

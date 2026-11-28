module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.Bounds

/-! # Gram checks for row 23072 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram42_left.bind (run row23072Orientation.signs 7 0x406164904061649061b061b5b051))).map Grid.toRows)
private def box23072_14_gram43_run0 : Option (Grid 12) := box23072_14_gram43_run0Rows.map Grid.ofRows
private theorem box23072_14_gram43_run0_eq : (box23072_14_gram42_left.bind (run row23072Orientation.signs 7 0x406164904061649061b061b5b051)) = box23072_14_gram43_run0 := by decide +kernel

private theorem box23072_14_gram43_run : box23072_14_gram42_left.bind (run row23072Orientation.signs 7 0x406164904061649061b061b5b051) = box23072_14_gram43_run0 :=
  box23072_14_gram43_run0_eq

private def box23072_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram43_run0 0 0 0 5 (177104068401801) false).map Grid.toRows)
private def box23072_14_gram43_left : Option (Grid 12) := box23072_14_gram43_leftRows.map Grid.ofRows
private theorem box23072_14_gram43_left_eq : splitChild? row23072Orientation.signs box23072_14_gram43_run0 0 0 0 5 (177104068401801) false = box23072_14_gram43_left := by decide +kernel

private def box23072_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram43_run0 0 0 0 5 (177104068401801) true).map Grid.toRows)
private def box23072_14_gram43_right : Option (Grid 12) := box23072_14_gram43_rightRows.map Grid.ofRows
private theorem box23072_14_gram43_right_eq : splitChild? row23072Orientation.signs box23072_14_gram43_run0 0 0 0 5 (177104068401801) true = box23072_14_gram43_right := by decide +kernel

private def box23072_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram43_left.bind (run row23072Orientation.signs 32 0x71baa187a164a072a2b1a0b1a261b721a6b071baa187a164a072a2b1a0b1a261a6b071baa187a164a072a2b1a0b1b781a261b251a6b021307120321071baa187a164a072a2b1a0b1a261a6b02130321071baa187a164a072a2b1a0b1a261b251a6b02130321071baa187a164a072a2b1a0b1b781a261a6b0712071baa187a164a072a2b1a0b1b781a261b251a6b0649021307120321071baa187a164a072a2b1a0b1b781a2614061b251649021307120321071baa187a164b7814061649021307120321071baa1b8b7a8a164a8b1b781a86140616490213071203210a164703286b1406161b06490213032106052b05121505310))).map Grid.toRows)
private def box23072_14_gram44_run0 : Option (Grid 12) := box23072_14_gram44_run0Rows.map Grid.ofRows
private theorem box23072_14_gram44_run0_eq : (box23072_14_gram43_left.bind (run row23072Orientation.signs 32 0x71baa187a164a072a2b1a0b1a261b721a6b071baa187a164a072a2b1a0b1a261a6b071baa187a164a072a2b1a0b1b781a261b251a6b021307120321071baa187a164a072a2b1a0b1a261a6b02130321071baa187a164a072a2b1a0b1a261b251a6b02130321071baa187a164a072a2b1a0b1b781a261a6b0712071baa187a164a072a2b1a0b1b781a261b251a6b0649021307120321071baa187a164a072a2b1a0b1b781a2614061b251649021307120321071baa187a164b7814061649021307120321071baa1b8b7a8a164a8b1b781a86140616490213071203210a164703286b1406161b06490213032106052b05121505310)) = box23072_14_gram44_run0 := by decide +kernel

private def box23072_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram44_run0.bind (run row23072Orientation.signs 32 0x71baa187a164a072a2b1a0b1a261b721a6b071baa187a164a072a2b1a0b1a261a6b071baa187a164a072a2b1a0b1b781a261b251a6b021307120321071baa187a164a072a2b1a0b1a261a6b02130321071baa187a164a072a2b1a0b1a261b251a6b02130321071baa187a164a072a2b1a0b1b781a261a6b0712071baa187a164a072a2b1a0b1b781a261b251a6b0649021307120321071baa187a164a072a2b1a0b1b781a2614061b251649021307120321071ba))).map Grid.toRows)
private def box23072_14_gram44_run32 : Option (Grid 12) := box23072_14_gram44_run32Rows.map Grid.ofRows
private theorem box23072_14_gram44_run32_eq : (box23072_14_gram44_run0.bind (run row23072Orientation.signs 32 0x71baa187a164a072a2b1a0b1a261b721a6b071baa187a164a072a2b1a0b1a261a6b071baa187a164a072a2b1a0b1b781a261b251a6b021307120321071baa187a164a072a2b1a0b1a261a6b02130321071baa187a164a072a2b1a0b1a261b251a6b02130321071baa187a164a072a2b1a0b1b781a261a6b0712071baa187a164a072a2b1a0b1b781a261b251a6b0649021307120321071baa187a164a072a2b1a0b1b781a2614061b251649021307120321071ba)) = box23072_14_gram44_run32 := by decide +kernel

private def box23072_14_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram44_run32.bind (run row23072Orientation.signs 32 0x71baa187a164a072a2b1a0b1a261b721a6b071baa187a164a072a2b1a0b1a261a6b071baa187a164a072a2b1a0b1b781a261b251a6b021307120321071baa187a164a072a2b1a0b1a261a6b02130321071baa187a164a072a2b1a0b1a261b251a6b02130321071baa187a164a072a2b1a0b1b781))).map Grid.toRows)
private def box23072_14_gram44_run64 : Option (Grid 12) := box23072_14_gram44_run64Rows.map Grid.ofRows
private theorem box23072_14_gram44_run64_eq : (box23072_14_gram44_run32.bind (run row23072Orientation.signs 32 0x71baa187a164a072a2b1a0b1a261b721a6b071baa187a164a072a2b1a0b1a261a6b071baa187a164a072a2b1a0b1b781a261b251a6b021307120321071baa187a164a072a2b1a0b1a261a6b02130321071baa187a164a072a2b1a0b1a261b251a6b02130321071baa187a164a072a2b1a0b1b781)) = box23072_14_gram44_run64 := by decide +kernel

private def box23072_14_gram44_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram44_run64.bind (run row23072Orientation.signs 26 0x71baa187a164a072a2b1a0b1a261b721a6b071baa187a164a072a2b1a0b1a261a6b071baa187a164a072a2b1a0b1b781a261b251))).map Grid.toRows)
private def box23072_14_gram44_run96 : Option (Grid 12) := box23072_14_gram44_run96Rows.map Grid.ofRows
private theorem box23072_14_gram44_run96_eq : (box23072_14_gram44_run64.bind (run row23072Orientation.signs 26 0x71baa187a164a072a2b1a0b1a261b721a6b071baa187a164a072a2b1a0b1a261a6b071baa187a164a072a2b1a0b1b781a261b251)) = box23072_14_gram44_run96 := by decide +kernel

private theorem box23072_14_gram44_run : box23072_14_gram43_left.bind (run row23072Orientation.signs 122 0x71baa187a164a072a2b1a0b1a261b721a6b071baa187a164a072a2b1a0b1a261a6b071baa187a164a072a2b1a0b1b781a261b251a6b021307120321071baa187a164a072a2b1a0b1a261a6b02130321071baa187a164a072a2b1a0b1a261b251a6b02130321071baa187a164a072a2b1a0b1b781a261a6b0712071baa187a164a072a2b1a0b1b781a261b251a6b0649021307120321071baa187a164a072a2b1a0b1b781a2614061b251649021307120321071baa187a164b7814061649021307120321071baa1b8b7a8a164a8b1b781a86140616490213071203210a164703286b1406161b06490213032106052b05121505310) = box23072_14_gram44_run96 :=
  run_from_eq row23072Orientation.signs 32 90 0x71baa187a164a072a2b1a0b1a261b721a6b071baa187a164a072a2b1a0b1a261a6b071baa187a164a072a2b1a0b1b781a261b251a6b021307120321071baa187a164a072a2b1a0b1a261a6b02130321071baa187a164a072a2b1a0b1a261b251a6b02130321071baa187a164a072a2b1a0b1b781a261a6b0712071baa187a164a072a2b1a0b1b781a261b251a6b0649021307120321071baa187a164a072a2b1a0b1b781a2614061b251649021307120321071baa187a164b7814061649021307120321071baa1b8b7a8a164a8b1b781a86140616490213071203210a164703286b1406161b06490213032106052b05121505310 box23072_14_gram44_run0_eq (run_from_eq row23072Orientation.signs 32 58 0x71baa187a164a072a2b1a0b1a261b721a6b071baa187a164a072a2b1a0b1a261a6b071baa187a164a072a2b1a0b1b781a261b251a6b021307120321071baa187a164a072a2b1a0b1a261a6b02130321071baa187a164a072a2b1a0b1a261b251a6b02130321071baa187a164a072a2b1a0b1b781a261a6b0712071baa187a164a072a2b1a0b1b781a261b251a6b0649021307120321071baa187a164a072a2b1a0b1b781a2614061b251649021307120321071ba box23072_14_gram44_run32_eq (run_from_eq row23072Orientation.signs 32 26 0x71baa187a164a072a2b1a0b1a261b721a6b071baa187a164a072a2b1a0b1a261a6b071baa187a164a072a2b1a0b1b781a261b251a6b021307120321071baa187a164a072a2b1a0b1a261a6b02130321071baa187a164a072a2b1a0b1a261b251a6b02130321071baa187a164a072a2b1a0b1b781 box23072_14_gram44_run64_eq (box23072_14_gram44_run96_eq)))

private def box23072_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram44_run96 0 0 1 11 (99061108965030) false).map Grid.toRows)
private def box23072_14_gram44_left : Option (Grid 12) := box23072_14_gram44_leftRows.map Grid.ofRows
private theorem box23072_14_gram44_left_eq : splitChild? row23072Orientation.signs box23072_14_gram44_run96 0 0 1 11 (99061108965030) false = box23072_14_gram44_left := by decide +kernel

private def box23072_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram44_run96 0 0 1 11 (99061108965030) true).map Grid.toRows)
private def box23072_14_gram44_right : Option (Grid 12) := box23072_14_gram44_rightRows.map Grid.ofRows
private theorem box23072_14_gram44_right_eq : splitChild? row23072Orientation.signs box23072_14_gram44_run96 0 0 1 11 (99061108965030) true = box23072_14_gram44_right := by decide +kernel

private def box23072_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram44_left.bind (run row23072Orientation.signs 32 0xa6717621a6b0a1b0614071ba40baa164a064a072605265b1a2b1b7a1a2714061b721a6b061b0b4906490b960b21071baa1b8a28761b5a1648253a072605285b165b1a2b1a0b1b251b051b721a6b0))).map Grid.toRows)
private def box23072_14_gram45_run0 : Option (Grid 12) := box23072_14_gram45_run0Rows.map Grid.ofRows
private theorem box23072_14_gram45_run0_eq : (box23072_14_gram44_left.bind (run row23072Orientation.signs 32 0xa6717621a6b0a1b0614071ba40baa164a064a072605265b1a2b1b7a1a2714061b721a6b061b0b4906490b960b21071baa1b8a28761b5a1648253a072605285b165b1a2b1a0b1b251b051b721a6b0)) = box23072_14_gram45_run0 := by decide +kernel

private def box23072_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram45_run0.bind (run row23072Orientation.signs 7 0xa6717621a6b0a1b0614071ba40ba))).map Grid.toRows)
private def box23072_14_gram45_run32 : Option (Grid 12) := box23072_14_gram45_run32Rows.map Grid.ofRows
private theorem box23072_14_gram45_run32_eq : (box23072_14_gram45_run0.bind (run row23072Orientation.signs 7 0xa6717621a6b0a1b0614071ba40ba)) = box23072_14_gram45_run32 := by decide +kernel

private theorem box23072_14_gram45_run : box23072_14_gram44_left.bind (run row23072Orientation.signs 39 0xa6717621a6b0a1b0614071ba40baa164a064a072605265b1a2b1b7a1a2714061b721a6b061b0b4906490b960b21071baa1b8a28761b5a1648253a072605285b165b1a2b1a0b1b251b051b721a6b0) = box23072_14_gram45_run32 :=
  run_from_eq row23072Orientation.signs 32 7 0xa6717621a6b0a1b0614071ba40baa164a064a072605265b1a2b1b7a1a2714061b721a6b061b0b4906490b960b21071baa1b8a28761b5a1648253a072605285b165b1a2b1a0b1b251b051b721a6b0 box23072_14_gram45_run0_eq (box23072_14_gram45_run32_eq)

def box23072_14_gram45 : Tree 12 := .close 39 0xa6717621a6b0a1b0614071ba40baa164a064a072605265b1a2b1b7a1a2714061b721a6b061b0b4906490b960b21071baa1b8a28761b5a1648253a072605285b165b1a2b1a0b1b251b051b721a6b0
private theorem box23072_14_gram45_checked : box23072_14_gram45.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram45_run (by decide +kernel)

private def box23072_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram44_right.bind (run row23072Orientation.signs 17 0xb0a4a072a2b1a271a2614061b490b960b21071ba61b5a164a6b1b051b72161b0b210))).map Grid.toRows)
private def box23072_14_gram46_run0 : Option (Grid 12) := box23072_14_gram46_run0Rows.map Grid.ofRows
private theorem box23072_14_gram46_run0_eq : (box23072_14_gram44_right.bind (run row23072Orientation.signs 17 0xb0a4a072a2b1a271a2614061b490b960b21071ba61b5a164a6b1b051b72161b0b210)) = box23072_14_gram46_run0 := by decide +kernel

private theorem box23072_14_gram46_run : box23072_14_gram44_right.bind (run row23072Orientation.signs 17 0xb0a4a072a2b1a271a2614061b490b960b21071ba61b5a164a6b1b051b72161b0b210) = box23072_14_gram46_run0 :=
  box23072_14_gram46_run0_eq

def box23072_14_gram46 : Tree 12 := .close 17 0xb0a4a072a2b1a271a2614061b490b960b21071ba61b5a164a6b1b051b72161b0b210
private theorem box23072_14_gram46_checked : box23072_14_gram46.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram46_run (by decide +kernel)

def box23072_14_gram44 : Tree 12 := .split 122 0x71baa187a164a072a2b1a0b1a261b721a6b071baa187a164a072a2b1a0b1a261a6b071baa187a164a072a2b1a0b1b781a261b251a6b021307120321071baa187a164a072a2b1a0b1a261a6b02130321071baa187a164a072a2b1a0b1a261b251a6b02130321071baa187a164a072a2b1a0b1b781a261a6b0712071baa187a164a072a2b1a0b1b781a261b251a6b0649021307120321071baa187a164a072a2b1a0b1b781a2614061b251649021307120321071baa187a164b7814061649021307120321071baa1b8b7a8a164a8b1b781a86140616490213071203210a164703286b1406161b06490213032106052b05121505310 1 11 (99061108965030) box23072_14_gram45 box23072_14_gram46
private theorem box23072_14_gram44_checked : box23072_14_gram44.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram44_run box23072_14_gram44_left_eq box23072_14_gram44_right_eq box23072_14_gram45_checked box23072_14_gram46_checked

private def box23072_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram43_right.bind (run row23072Orientation.signs 11 0xa1877132a86171203210a164703286b1738521505310))).map Grid.toRows)
private def box23072_14_gram47_run0 : Option (Grid 12) := box23072_14_gram47_run0Rows.map Grid.ofRows
private theorem box23072_14_gram47_run0_eq : (box23072_14_gram43_right.bind (run row23072Orientation.signs 11 0xa1877132a86171203210a164703286b1738521505310)) = box23072_14_gram47_run0 := by decide +kernel

private theorem box23072_14_gram47_run : box23072_14_gram43_right.bind (run row23072Orientation.signs 11 0xa1877132a86171203210a164703286b1738521505310) = box23072_14_gram47_run0 :=
  box23072_14_gram47_run0_eq

private def box23072_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram47_run0 0 0 1 11 (99061108965030) false).map Grid.toRows)
private def box23072_14_gram47_left : Option (Grid 12) := box23072_14_gram47_leftRows.map Grid.ofRows
private theorem box23072_14_gram47_left_eq : splitChild? row23072Orientation.signs box23072_14_gram47_run0 0 0 1 11 (99061108965030) false = box23072_14_gram47_left := by decide +kernel

private def box23072_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram47_run0 0 0 1 11 (99061108965030) true).map Grid.toRows)
private def box23072_14_gram47_right : Option (Grid 12) := box23072_14_gram47_rightRows.map Grid.ofRows
private theorem box23072_14_gram47_right_eq : splitChild? row23072Orientation.signs box23072_14_gram47_run0 0 0 1 11 (99061108965030) true = box23072_14_gram47_right := by decide +kernel

private def box23072_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram47_left.bind (run row23072Orientation.signs 32 0xa16465b154b1a6b061b0b4906490a0b1b4a14051a164605265b154b161b0b49064904051a6b0605265b154b1b4a1a06161b0b490b960a1b861b57385a8b185b1a0b1b051))).map Grid.toRows)
private def box23072_14_gram48_run0 : Option (Grid 12) := box23072_14_gram48_run0Rows.map Grid.ofRows
private theorem box23072_14_gram48_run0_eq : (box23072_14_gram47_left.bind (run row23072Orientation.signs 32 0xa16465b154b1a6b061b0b4906490a0b1b4a14051a164605265b154b161b0b49064904051a6b0605265b154b1b4a1a06161b0b490b960a1b861b57385a8b185b1a0b1b051)) = box23072_14_gram48_run0 := by decide +kernel

private def box23072_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram48_run0.bind (run row23072Orientation.signs 2 0xa16465b1))).map Grid.toRows)
private def box23072_14_gram48_run32 : Option (Grid 12) := box23072_14_gram48_run32Rows.map Grid.ofRows
private theorem box23072_14_gram48_run32_eq : (box23072_14_gram48_run0.bind (run row23072Orientation.signs 2 0xa16465b1)) = box23072_14_gram48_run32 := by decide +kernel

private theorem box23072_14_gram48_run : box23072_14_gram47_left.bind (run row23072Orientation.signs 34 0xa16465b154b1a6b061b0b4906490a0b1b4a14051a164605265b154b161b0b49064904051a6b0605265b154b1b4a1a06161b0b490b960a1b861b57385a8b185b1a0b1b051) = box23072_14_gram48_run32 :=
  run_from_eq row23072Orientation.signs 32 2 0xa16465b154b1a6b061b0b4906490a0b1b4a14051a164605265b154b161b0b49064904051a6b0605265b154b1b4a1a06161b0b490b960a1b861b57385a8b185b1a0b1b051 box23072_14_gram48_run0_eq (box23072_14_gram48_run32_eq)

private def box23072_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram48_run32 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box23072_14_gram48_left : Option (Grid 12) := box23072_14_gram48_leftRows.map Grid.ofRows
private theorem box23072_14_gram48_left_eq : splitChild? row23072Orientation.signs box23072_14_gram48_run32 0 0 0 5 (182474960625252) false = box23072_14_gram48_left := by decide +kernel

private def box23072_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram48_run32 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box23072_14_gram48_right : Option (Grid 12) := box23072_14_gram48_rightRows.map Grid.ofRows
private theorem box23072_14_gram48_right_eq : splitChild? row23072Orientation.signs box23072_14_gram48_run32 0 0 0 5 (182474960625252) true = box23072_14_gram48_right := by decide +kernel

private def box23072_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram48_left.bind (run row23072Orientation.signs 26 0xb0a4a072a2b1a271405171baa16454b1b4a1b781a6b0b4906490b9607120a0726052b7327132a2b1b351b251b051325021505310))).map Grid.toRows)
private def box23072_14_gram49_run0 : Option (Grid 12) := box23072_14_gram49_run0Rows.map Grid.ofRows
private theorem box23072_14_gram49_run0_eq : (box23072_14_gram48_left.bind (run row23072Orientation.signs 26 0xb0a4a072a2b1a271405171baa16454b1b4a1b781a6b0b4906490b9607120a0726052b7327132a2b1b351b251b051325021505310)) = box23072_14_gram49_run0 := by decide +kernel

private theorem box23072_14_gram49_run : box23072_14_gram48_left.bind (run row23072Orientation.signs 26 0xb0a4a072a2b1a271405171baa16454b1b4a1b781a6b0b4906490b9607120a0726052b7327132a2b1b351b251b051325021505310) = box23072_14_gram49_run0 :=
  box23072_14_gram49_run0_eq

def box23072_14_gram49 : Tree 12 := .close 26 0xb0a4a072a2b1a271405171baa16454b1b4a1b781a6b0b4906490b9607120a0726052b7327132a2b1b351b251b051325021505310
private theorem box23072_14_gram49_checked : box23072_14_gram49.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram49_run (by decide +kernel)

private def box23072_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram48_right.bind (run row23072Orientation.signs 32 0x10b5b0a4a072a2b140b1a271b4a0a18771a4a164a072a132a2b1a271746140517621a6b061b074ba71baa087a164a35480b3705260527532a5b165b154b1a2b1b781a6b061b0b4906490b9607120b3103210a3b8b7a8a08780b38053705360527532a0b1b3514351b251b0514051325021505310))).map Grid.toRows)
private def box23072_14_gram50_run0 : Option (Grid 12) := box23072_14_gram50_run0Rows.map Grid.ofRows
private theorem box23072_14_gram50_run0_eq : (box23072_14_gram48_right.bind (run row23072Orientation.signs 32 0x10b5b0a4a072a2b140b1a271b4a0a18771a4a164a072a132a2b1a271746140517621a6b061b074ba71baa087a164a35480b3705260527532a5b165b154b1a2b1b781a6b061b0b4906490b9607120b3103210a3b8b7a8a08780b38053705360527532a0b1b3514351b251b0514051325021505310)) = box23072_14_gram50_run0 := by decide +kernel

private def box23072_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram50_run0.bind (run row23072Orientation.signs 26 0x10b5b0a4a072a2b140b1a271b4a0a18771a4a164a072a132a2b1a271746140517621a6b061b074ba71baa087a164a35480b37052))).map Grid.toRows)
private def box23072_14_gram50_run32 : Option (Grid 12) := box23072_14_gram50_run32Rows.map Grid.ofRows
private theorem box23072_14_gram50_run32_eq : (box23072_14_gram50_run0.bind (run row23072Orientation.signs 26 0x10b5b0a4a072a2b140b1a271b4a0a18771a4a164a072a132a2b1a271746140517621a6b061b074ba71baa087a164a35480b37052)) = box23072_14_gram50_run32 := by decide +kernel

private theorem box23072_14_gram50_run : box23072_14_gram48_right.bind (run row23072Orientation.signs 58 0x10b5b0a4a072a2b140b1a271b4a0a18771a4a164a072a132a2b1a271746140517621a6b061b074ba71baa087a164a35480b3705260527532a5b165b154b1a2b1b781a6b061b0b4906490b9607120b3103210a3b8b7a8a08780b38053705360527532a0b1b3514351b251b0514051325021505310) = box23072_14_gram50_run32 :=
  run_from_eq row23072Orientation.signs 32 26 0x10b5b0a4a072a2b140b1a271b4a0a18771a4a164a072a132a2b1a271746140517621a6b061b074ba71baa087a164a35480b3705260527532a5b165b154b1a2b1b781a6b061b0b4906490b9607120b3103210a3b8b7a8a08780b38053705360527532a0b1b3514351b251b0514051325021505310 box23072_14_gram50_run0_eq (box23072_14_gram50_run32_eq)

def box23072_14_gram50 : Tree 12 := .close 58 0x10b5b0a4a072a2b140b1a271b4a0a18771a4a164a072a132a2b1a271746140517621a6b061b074ba71baa087a164a35480b3705260527532a5b165b154b1a2b1b781a6b061b0b4906490b9607120b3103210a3b8b7a8a08780b38053705360527532a0b1b3514351b251b0514051325021505310
private theorem box23072_14_gram50_checked : box23072_14_gram50.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram50_run (by decide +kernel)

def box23072_14_gram48 : Tree 12 := .split 34 0xa16465b154b1a6b061b0b4906490a0b1b4a14051a164605265b154b161b0b49064904051a6b0605265b154b1b4a1a06161b0b490b960a1b861b57385a8b185b1a0b1b051 0 5 (182474960625252) box23072_14_gram49 box23072_14_gram50
private theorem box23072_14_gram48_checked : box23072_14_gram48.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram48_run box23072_14_gram48_left_eq box23072_14_gram48_right_eq box23072_14_gram49_checked box23072_14_gram50_checked

private def box23072_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram47_right.bind (run row23072Orientation.signs 19 0x74ba71bab7a8a164b4906490b960a1b86052a8b165b1a861406161b061b586b1b781b05161b0))).map Grid.toRows)
private def box23072_14_gram51_run0 : Option (Grid 12) := box23072_14_gram51_run0Rows.map Grid.ofRows
private theorem box23072_14_gram51_run0_eq : (box23072_14_gram47_right.bind (run row23072Orientation.signs 19 0x74ba71bab7a8a164b4906490b960a1b86052a8b165b1a861406161b061b586b1b781b05161b0)) = box23072_14_gram51_run0 := by decide +kernel

private theorem box23072_14_gram51_run : box23072_14_gram47_right.bind (run row23072Orientation.signs 19 0x74ba71bab7a8a164b4906490b960a1b86052a8b165b1a861406161b061b586b1b781b05161b0) = box23072_14_gram51_run0 :=
  box23072_14_gram51_run0_eq

private def box23072_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram51_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box23072_14_gram51_left : Option (Grid 12) := box23072_14_gram51_leftRows.map Grid.ofRows
private theorem box23072_14_gram51_left_eq : splitChild? row23072Orientation.signs box23072_14_gram51_run0 0 0 0 5 (182474960625252) false = box23072_14_gram51_left := by decide +kernel

private def box23072_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram51_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box23072_14_gram51_right : Option (Grid 12) := box23072_14_gram51_rightRows.map Grid.ofRows
private theorem box23072_14_gram51_right_eq : splitChild? row23072Orientation.signs box23072_14_gram51_run0 0 0 0 5 (182474960625252) true = box23072_14_gram51_right := by decide +kernel

private def box23072_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram51_left.bind (run row23072Orientation.signs 27 0xa072a2b1a0b1a27171baa187b7a471a4a164b78174617621a6b061b0b4a0b4906490b9607120a0726052a2b1a0b1a261b251b0512150))).map Grid.toRows)
private def box23072_14_gram52_run0 : Option (Grid 12) := box23072_14_gram52_run0Rows.map Grid.ofRows
private theorem box23072_14_gram52_run0_eq : (box23072_14_gram51_left.bind (run row23072Orientation.signs 27 0xa072a2b1a0b1a27171baa187b7a471a4a164b78174617621a6b061b0b4a0b4906490b9607120a0726052a2b1a0b1a261b251b0512150)) = box23072_14_gram52_run0 := by decide +kernel

private theorem box23072_14_gram52_run : box23072_14_gram51_left.bind (run row23072Orientation.signs 27 0xa072a2b1a0b1a27171baa187b7a471a4a164b78174617621a6b061b0b4a0b4906490b9607120a0726052a2b1a0b1a261b251b0512150) = box23072_14_gram52_run0 :=
  box23072_14_gram52_run0_eq

def box23072_14_gram52 : Tree 12 := .close 27 0xa072a2b1a0b1a27171baa187b7a471a4a164b78174617621a6b061b0b4a0b4906490b9607120a0726052a2b1a0b1a261b251b0512150
private theorem box23072_14_gram52_checked : box23072_14_gram52.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram52_run (by decide +kernel)

private def box23072_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram51_right.bind (run row23072Orientation.signs 32 0xb07474b140b1b7a1b471b741b4a0b49074ba71baa187a1647164a072a2b1b7a174614051b7217621a6b0b490649074ba71baa087b7a4a16480b370526052b7327532703265b154b17461406176217321a6b061b0b4906490b960b4607120b3103210738571a48053a07260527532a2b1a0b17461b351b251b0517621325021505310))).map Grid.toRows)
private def box23072_14_gram53_run0 : Option (Grid 12) := box23072_14_gram53_run0Rows.map Grid.ofRows
private theorem box23072_14_gram53_run0_eq : (box23072_14_gram51_right.bind (run row23072Orientation.signs 32 0xb07474b140b1b7a1b471b741b4a0b49074ba71baa187a1647164a072a2b1b7a174614051b7217621a6b0b490649074ba71baa087b7a4a16480b370526052b7327532703265b154b17461406176217321a6b061b0b4906490b960b4607120b3103210738571a48053a07260527532a2b1a0b17461b351b251b0517621325021505310)) = box23072_14_gram53_run0 := by decide +kernel

private def box23072_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram53_run0.bind (run row23072Orientation.signs 32 0xb07474b140b1b7a1b471b741b4a0b49074ba71baa187a1647164a072a2b1b7a174614051b7217621a6b0b490649074ba71baa087b7a4a16480b370526052b7327532))).map Grid.toRows)
private def box23072_14_gram53_run32 : Option (Grid 12) := box23072_14_gram53_run32Rows.map Grid.ofRows
private theorem box23072_14_gram53_run32_eq : (box23072_14_gram53_run0.bind (run row23072Orientation.signs 32 0xb07474b140b1b7a1b471b741b4a0b49074ba71baa187a1647164a072a2b1b7a174614051b7217621a6b0b490649074ba71baa087b7a4a16480b370526052b7327532)) = box23072_14_gram53_run32 := by decide +kernel

private def box23072_14_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram53_run32.bind (run row23072Orientation.signs 1 0xb074))).map Grid.toRows)
private def box23072_14_gram53_run64 : Option (Grid 12) := box23072_14_gram53_run64Rows.map Grid.ofRows
private theorem box23072_14_gram53_run64_eq : (box23072_14_gram53_run32.bind (run row23072Orientation.signs 1 0xb074)) = box23072_14_gram53_run64 := by decide +kernel

private theorem box23072_14_gram53_run : box23072_14_gram51_right.bind (run row23072Orientation.signs 65 0xb07474b140b1b7a1b471b741b4a0b49074ba71baa187a1647164a072a2b1b7a174614051b7217621a6b0b490649074ba71baa087b7a4a16480b370526052b7327532703265b154b17461406176217321a6b061b0b4906490b960b4607120b3103210738571a48053a07260527532a2b1a0b17461b351b251b0517621325021505310) = box23072_14_gram53_run64 :=
  run_from_eq row23072Orientation.signs 32 33 0xb07474b140b1b7a1b471b741b4a0b49074ba71baa187a1647164a072a2b1b7a174614051b7217621a6b0b490649074ba71baa087b7a4a16480b370526052b7327532703265b154b17461406176217321a6b061b0b4906490b960b4607120b3103210738571a48053a07260527532a2b1a0b17461b351b251b0517621325021505310 box23072_14_gram53_run0_eq (run_from_eq row23072Orientation.signs 32 1 0xb07474b140b1b7a1b471b741b4a0b49074ba71baa187a1647164a072a2b1b7a174614051b7217621a6b0b490649074ba71baa087b7a4a16480b370526052b7327532 box23072_14_gram53_run32_eq (box23072_14_gram53_run64_eq))

def box23072_14_gram53 : Tree 12 := .close 65 0xb07474b140b1b7a1b471b741b4a0b49074ba71baa187a1647164a072a2b1b7a174614051b7217621a6b0b490649074ba71baa087b7a4a16480b370526052b7327532703265b154b17461406176217321a6b061b0b4906490b960b4607120b3103210738571a48053a07260527532a2b1a0b17461b351b251b0517621325021505310
private theorem box23072_14_gram53_checked : box23072_14_gram53.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram53_run (by decide +kernel)

def box23072_14_gram51 : Tree 12 := .split 19 0x74ba71bab7a8a164b4906490b960a1b86052a8b165b1a861406161b061b586b1b781b05161b0 0 5 (182474960625252) box23072_14_gram52 box23072_14_gram53
private theorem box23072_14_gram51_checked : box23072_14_gram51.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram51_run box23072_14_gram51_left_eq box23072_14_gram51_right_eq box23072_14_gram52_checked box23072_14_gram53_checked

def box23072_14_gram47 : Tree 12 := .split 11 0xa1877132a86171203210a164703286b1738521505310 1 11 (99061108965030) box23072_14_gram48 box23072_14_gram51
private theorem box23072_14_gram47_checked : box23072_14_gram47.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram47_run box23072_14_gram47_left_eq box23072_14_gram47_right_eq box23072_14_gram48_checked box23072_14_gram51_checked

def box23072_14_gram43 : Tree 12 := .split 7 0x406164904061649061b061b5b051 0 5 (177104068401801) box23072_14_gram44 box23072_14_gram47
theorem box23072_14_gram43_checked : box23072_14_gram43.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram43_run box23072_14_gram43_left_eq box23072_14_gram43_right_eq box23072_14_gram44_checked box23072_14_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

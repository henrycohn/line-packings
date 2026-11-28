module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram763_right.bind (run row17503Orientation.signs 2 0xa310a081))).map Grid.toRows)
private def box17503_7_gram821_run0 : Option (Grid 11) := box17503_7_gram821_run0Rows.map Grid.ofRows
private theorem box17503_7_gram821_run0_eq : (box17503_7_gram763_right.bind (run row17503Orientation.signs 2 0xa310a081)) = box17503_7_gram821_run0 := by decide +kernel

private theorem box17503_7_gram821_run : box17503_7_gram763_right.bind (run row17503Orientation.signs 2 0xa310a081) = box17503_7_gram821_run0 :=
  box17503_7_gram821_run0_eq

private def box17503_7_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram821_run0 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram821_left : Option (Grid 11) := box17503_7_gram821_leftRows.map Grid.ofRows
private theorem box17503_7_gram821_left_eq : splitChild? row17503Orientation.signs box17503_7_gram821_run0 0 0 8 10 (-121628468289458) false = box17503_7_gram821_left := by decide +kernel

private def box17503_7_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram821_run0 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram821_right : Option (Grid 11) := box17503_7_gram821_rightRows.map Grid.ofRows
private theorem box17503_7_gram821_right_eq : splitChild? row17503Orientation.signs box17503_7_gram821_run0 0 0 8 10 (-121628468289458) true = box17503_7_gram821_right := by decide +kernel

private def box17503_7_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram821_left.bind (run row17503Orientation.signs 3 0x91a891a4a981))).map Grid.toRows)
private def box17503_7_gram822_run0 : Option (Grid 11) := box17503_7_gram822_run0Rows.map Grid.ofRows
private theorem box17503_7_gram822_run0_eq : (box17503_7_gram821_left.bind (run row17503Orientation.signs 3 0x91a891a4a981)) = box17503_7_gram822_run0 := by decide +kernel

private theorem box17503_7_gram822_run : box17503_7_gram821_left.bind (run row17503Orientation.signs 3 0x91a891a4a981) = box17503_7_gram822_run0 :=
  box17503_7_gram822_run0_eq

def box17503_7_gram822 : Tree 11 := .close 3 0x91a891a4a981
private theorem box17503_7_gram822_checked : box17503_7_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram821_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram822_run (by decide +kernel)

private def box17503_7_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram821_right.bind (run row17503Orientation.signs 6 0xa94191a451a4a94153a891a8))).map Grid.toRows)
private def box17503_7_gram823_run0 : Option (Grid 11) := box17503_7_gram823_run0Rows.map Grid.ofRows
private theorem box17503_7_gram823_run0_eq : (box17503_7_gram821_right.bind (run row17503Orientation.signs 6 0xa94191a451a4a94153a891a8)) = box17503_7_gram823_run0 := by decide +kernel

private theorem box17503_7_gram823_run : box17503_7_gram821_right.bind (run row17503Orientation.signs 6 0xa94191a451a4a94153a891a8) = box17503_7_gram823_run0 :=
  box17503_7_gram823_run0_eq

private def box17503_7_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram823_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram823_left : Option (Grid 11) := box17503_7_gram823_leftRows.map Grid.ofRows
private theorem box17503_7_gram823_left_eq : splitChild? row17503Orientation.signs box17503_7_gram823_run0 0 0 1 8 (173097215861337) false = box17503_7_gram823_left := by decide +kernel

private def box17503_7_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram823_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram823_right : Option (Grid 11) := box17503_7_gram823_rightRows.map Grid.ofRows
private theorem box17503_7_gram823_right_eq : splitChild? row17503Orientation.signs box17503_7_gram823_run0 0 0 1 8 (173097215861337) true = box17503_7_gram823_right := by decide +kernel

private def box17503_7_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram823_left.bind (run row17503Orientation.signs 8 0x95a35031a310519895a3718387a19381a0818031))).map Grid.toRows)
private def box17503_7_gram824_run0 : Option (Grid 11) := box17503_7_gram824_run0Rows.map Grid.ofRows
private theorem box17503_7_gram824_run0_eq : (box17503_7_gram823_left.bind (run row17503Orientation.signs 8 0x95a35031a310519895a3718387a19381a0818031)) = box17503_7_gram824_run0 := by decide +kernel

private def box17503_7_gram824_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram824_run0.bind (run row17503Orientation.signs 2 0x95a35031))).map Grid.toRows)
private def box17503_7_gram824_run8 : Option (Grid 11) := box17503_7_gram824_run8Rows.map Grid.ofRows
private theorem box17503_7_gram824_run8_eq : (box17503_7_gram824_run0.bind (run row17503Orientation.signs 2 0x95a35031)) = box17503_7_gram824_run8 := by decide +kernel

private theorem box17503_7_gram824_run : box17503_7_gram823_left.bind (run row17503Orientation.signs 10 0x95a35031a310519895a3718387a19381a0818031) = box17503_7_gram824_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x95a35031a310519895a3718387a19381a0818031 box17503_7_gram824_run0_eq (box17503_7_gram824_run8_eq)

private def box17503_7_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram824_run8 0 0 1 10 (168918447954524) false).map Grid.toRows)
private def box17503_7_gram824_left : Option (Grid 11) := box17503_7_gram824_leftRows.map Grid.ofRows
private theorem box17503_7_gram824_left_eq : splitChild? row17503Orientation.signs box17503_7_gram824_run8 0 0 1 10 (168918447954524) false = box17503_7_gram824_left := by decide +kernel

private def box17503_7_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram824_run8 0 0 1 10 (168918447954524) true).map Grid.toRows)
private def box17503_7_gram824_right : Option (Grid 11) := box17503_7_gram824_rightRows.map Grid.ofRows
private theorem box17503_7_gram824_right_eq : splitChild? row17503Orientation.signs box17503_7_gram824_run8 0 0 1 10 (168918447954524) true = box17503_7_gram824_right := by decide +kernel

private def box17503_7_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram824_left.bind (run row17503Orientation.signs 8 0x6194a94164a995a891a484a140a1a941))).map Grid.toRows)
private def box17503_7_gram825_run0 : Option (Grid 11) := box17503_7_gram825_run0Rows.map Grid.ofRows
private theorem box17503_7_gram825_run0_eq : (box17503_7_gram824_left.bind (run row17503Orientation.signs 8 0x6194a94164a995a891a484a140a1a941)) = box17503_7_gram825_run0 := by decide +kernel

private theorem box17503_7_gram825_run : box17503_7_gram824_left.bind (run row17503Orientation.signs 8 0x6194a94164a995a891a484a140a1a941) = box17503_7_gram825_run0 :=
  box17503_7_gram825_run0_eq

private def box17503_7_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram825_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram825_left : Option (Grid 11) := box17503_7_gram825_leftRows.map Grid.ofRows
private theorem box17503_7_gram825_left_eq : splitChild? row17503Orientation.signs box17503_7_gram825_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram825_left := by decide +kernel

private def box17503_7_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram825_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram825_right : Option (Grid 11) := box17503_7_gram825_rightRows.map Grid.ofRows
private theorem box17503_7_gram825_right_eq : splitChild? row17503Orientation.signs box17503_7_gram825_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram825_right := by decide +kernel

private def box17503_7_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram825_left.bind (run row17503Orientation.signs 8 0x906260526571923190315031213061a993a853a85198329591a46194608492a3849193818671a941a31064a995a875a853a891a861a8a28591a487a184a1a981a381a081))).map Grid.toRows)
private def box17503_7_gram826_run0 : Option (Grid 11) := box17503_7_gram826_run0Rows.map Grid.ofRows
private theorem box17503_7_gram826_run0_eq : (box17503_7_gram825_left.bind (run row17503Orientation.signs 8 0x906260526571923190315031213061a993a853a85198329591a46194608492a3849193818671a941a31064a995a875a853a891a861a8a28591a487a184a1a981a381a081)) = box17503_7_gram826_run0 := by decide +kernel

private def box17503_7_gram826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram826_run0.bind (run row17503Orientation.signs 8 0x906260526571923190315031213061a993a853a85198329591a46194608492a3849193818671a941a31064a995a875a853a891a8))).map Grid.toRows)
private def box17503_7_gram826_run8 : Option (Grid 11) := box17503_7_gram826_run8Rows.map Grid.ofRows
private theorem box17503_7_gram826_run8_eq : (box17503_7_gram826_run0.bind (run row17503Orientation.signs 8 0x906260526571923190315031213061a993a853a85198329591a46194608492a3849193818671a941a31064a995a875a853a891a8)) = box17503_7_gram826_run8 := by decide +kernel

private def box17503_7_gram826_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram826_run8.bind (run row17503Orientation.signs 8 0x906260526571923190315031213061a993a853a85198329591a46194608492a384919381))).map Grid.toRows)
private def box17503_7_gram826_run16 : Option (Grid 11) := box17503_7_gram826_run16Rows.map Grid.ofRows
private theorem box17503_7_gram826_run16_eq : (box17503_7_gram826_run8.bind (run row17503Orientation.signs 8 0x906260526571923190315031213061a993a853a85198329591a46194608492a384919381)) = box17503_7_gram826_run16 := by decide +kernel

private def box17503_7_gram826_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram826_run16.bind (run row17503Orientation.signs 8 0x906260526571923190315031213061a993a853a8))).map Grid.toRows)
private def box17503_7_gram826_run24 : Option (Grid 11) := box17503_7_gram826_run24Rows.map Grid.ofRows
private theorem box17503_7_gram826_run24_eq : (box17503_7_gram826_run16.bind (run row17503Orientation.signs 8 0x906260526571923190315031213061a993a853a8)) = box17503_7_gram826_run24 := by decide +kernel

private def box17503_7_gram826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram826_run24.bind (run row17503Orientation.signs 2 0x90626052))).map Grid.toRows)
private def box17503_7_gram826_run32 : Option (Grid 11) := box17503_7_gram826_run32Rows.map Grid.ofRows
private theorem box17503_7_gram826_run32_eq : (box17503_7_gram826_run24.bind (run row17503Orientation.signs 2 0x90626052)) = box17503_7_gram826_run32 := by decide +kernel

private theorem box17503_7_gram826_run : box17503_7_gram825_left.bind (run row17503Orientation.signs 34 0x906260526571923190315031213061a993a853a85198329591a46194608492a3849193818671a941a31064a995a875a853a891a861a8a28591a487a184a1a981a381a081) = box17503_7_gram826_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x906260526571923190315031213061a993a853a85198329591a46194608492a3849193818671a941a31064a995a875a853a891a861a8a28591a487a184a1a981a381a081 box17503_7_gram826_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x906260526571923190315031213061a993a853a85198329591a46194608492a3849193818671a941a31064a995a875a853a891a8 box17503_7_gram826_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x906260526571923190315031213061a993a853a85198329591a46194608492a384919381 box17503_7_gram826_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x906260526571923190315031213061a993a853a8 box17503_7_gram826_run24_eq (box17503_7_gram826_run32_eq))))

def box17503_7_gram826 : Tree 11 := .close 34 0x906260526571923190315031213061a993a853a85198329591a46194608492a3849193818671a941a31064a995a875a853a891a861a8a28591a487a184a1a981a381a081
private theorem box17503_7_gram826_checked : box17503_7_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram825_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram826_run (by decide +kernel)

private def box17503_7_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram825_right.bind (run row17503Orientation.signs 8 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a461946052a941648095a8659891a46052849193818671a94195a8659891a46194a94164a995a875a891a861a850a8a985))).map Grid.toRows)
private def box17503_7_gram827_run0 : Option (Grid 11) := box17503_7_gram827_run0Rows.map Grid.ofRows
private theorem box17503_7_gram827_run0_eq : (box17503_7_gram825_right.bind (run row17503Orientation.signs 8 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a461946052a941648095a8659891a46052849193818671a94195a8659891a46194a94164a995a875a891a861a850a8a985)) = box17503_7_gram827_run0 := by decide +kernel

private def box17503_7_gram827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram827_run0.bind (run row17503Orientation.signs 8 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a461946052a941648095a8659891a46052849193818671a94195a8659891a46194))).map Grid.toRows)
private def box17503_7_gram827_run8 : Option (Grid 11) := box17503_7_gram827_run8Rows.map Grid.ofRows
private theorem box17503_7_gram827_run8_eq : (box17503_7_gram827_run0.bind (run row17503Orientation.signs 8 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a461946052a941648095a8659891a46052849193818671a94195a8659891a46194)) = box17503_7_gram827_run8 := by decide +kernel

private def box17503_7_gram827_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram827_run8.bind (run row17503Orientation.signs 8 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a461946052a941648095a8659891a46052))).map Grid.toRows)
private def box17503_7_gram827_run16 : Option (Grid 11) := box17503_7_gram827_run16Rows.map Grid.ofRows
private theorem box17503_7_gram827_run16_eq : (box17503_7_gram827_run8.bind (run row17503Orientation.signs 8 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a461946052a941648095a8659891a46052)) = box17503_7_gram827_run16 := by decide +kernel

private def box17503_7_gram827_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram827_run16.bind (run row17503Orientation.signs 8 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a4))).map Grid.toRows)
private def box17503_7_gram827_run24 : Option (Grid 11) := box17503_7_gram827_run24Rows.map Grid.ofRows
private theorem box17503_7_gram827_run24_eq : (box17503_7_gram827_run16.bind (run row17503Orientation.signs 8 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a4)) = box17503_7_gram827_run24 := by decide +kernel

private def box17503_7_gram827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram827_run24.bind (run row17503Orientation.signs 8 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381))).map Grid.toRows)
private def box17503_7_gram827_run32 : Option (Grid 11) := box17503_7_gram827_run32Rows.map Grid.ofRows
private theorem box17503_7_gram827_run32_eq : (box17503_7_gram827_run24.bind (run row17503Orientation.signs 8 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381)) = box17503_7_gram827_run32 := by decide +kernel

private def box17503_7_gram827_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram827_run32.bind (run row17503Orientation.signs 8 0x93109062605292a16571a251215061306310519850986084906260529031869065985098619460849062605286716371))).map Grid.toRows)
private def box17503_7_gram827_run40 : Option (Grid 11) := box17503_7_gram827_run40Rows.map Grid.ofRows
private theorem box17503_7_gram827_run40_eq : (box17503_7_gram827_run32.bind (run row17503Orientation.signs 8 0x93109062605292a16571a251215061306310519850986084906260529031869065985098619460849062605286716371)) = box17503_7_gram827_run40 := by decide +kernel

private def box17503_7_gram827_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram827_run40.bind (run row17503Orientation.signs 8 0x93109062605292a16571a2512150613063105198509860849062605290318690))).map Grid.toRows)
private def box17503_7_gram827_run48 : Option (Grid 11) := box17503_7_gram827_run48Rows.map Grid.ofRows
private theorem box17503_7_gram827_run48_eq : (box17503_7_gram827_run40.bind (run row17503Orientation.signs 8 0x93109062605292a16571a2512150613063105198509860849062605290318690)) = box17503_7_gram827_run48 := by decide +kernel

private def box17503_7_gram827_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram827_run48.bind (run row17503Orientation.signs 8 0x93109062605292a16571a25121506130))).map Grid.toRows)
private def box17503_7_gram827_run56 : Option (Grid 11) := box17503_7_gram827_run56Rows.map Grid.ofRows
private theorem box17503_7_gram827_run56_eq : (box17503_7_gram827_run48.bind (run row17503Orientation.signs 8 0x93109062605292a16571a25121506130)) = box17503_7_gram827_run56 := by decide +kernel

private theorem box17503_7_gram827_run : box17503_7_gram825_right.bind (run row17503Orientation.signs 64 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a461946052a941648095a8659891a46052849193818671a94195a8659891a46194a94164a995a875a891a861a850a8a985) = box17503_7_gram827_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a461946052a941648095a8659891a46052849193818671a94195a8659891a46194a94164a995a875a891a861a850a8a985 box17503_7_gram827_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a461946052a941648095a8659891a46052849193818671a94195a8659891a46194 box17503_7_gram827_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a461946052a941648095a8659891a46052 box17503_7_gram827_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a4 box17503_7_gram827_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381 box17503_7_gram827_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x93109062605292a16571a251215061306310519850986084906260529031869065985098619460849062605286716371 box17503_7_gram827_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x93109062605292a16571a2512150613063105198509860849062605290318690 box17503_7_gram827_run48_eq (box17503_7_gram827_run56_eq)))))))

def box17503_7_gram827 : Tree 11 := .close 64 0x93109062605292a16571a25121506130631051985098608490626052903186906598509861946084906260528671637164806120659861946084605284919381867190316480612095a86598928591a461946052a941648095a8659891a46052849193818671a94195a8659891a46194a94164a995a875a891a861a850a8a985
private theorem box17503_7_gram827_checked : box17503_7_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram825_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram827_run (by decide +kernel)

def box17503_7_gram825 : Tree 11 := .split 8 0x6194a94164a995a891a484a140a1a941 8 10 (-108957103927982) box17503_7_gram826 box17503_7_gram827
private theorem box17503_7_gram825_checked : box17503_7_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram824_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram825_run box17503_7_gram825_left_eq box17503_7_gram825_right_eq box17503_7_gram826_checked box17503_7_gram827_checked

private def box17503_7_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram824_right.bind (run row17503Orientation.signs 3 0x91a891a4a981))).map Grid.toRows)
private def box17503_7_gram828_run0 : Option (Grid 11) := box17503_7_gram828_run0Rows.map Grid.ofRows
private theorem box17503_7_gram828_run0_eq : (box17503_7_gram824_right.bind (run row17503Orientation.signs 3 0x91a891a4a981)) = box17503_7_gram828_run0 := by decide +kernel

private theorem box17503_7_gram828_run : box17503_7_gram824_right.bind (run row17503Orientation.signs 3 0x91a891a4a981) = box17503_7_gram828_run0 :=
  box17503_7_gram828_run0_eq

def box17503_7_gram828 : Tree 11 := .close 3 0x91a891a4a981
private theorem box17503_7_gram828_checked : box17503_7_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram824_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram828_run (by decide +kernel)

def box17503_7_gram824 : Tree 11 := .split 10 0x95a35031a310519895a3718387a19381a0818031 1 10 (168918447954524) box17503_7_gram825 box17503_7_gram828
private theorem box17503_7_gram824_checked : box17503_7_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram823_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram824_run box17503_7_gram824_left_eq box17503_7_gram824_right_eq box17503_7_gram825_checked box17503_7_gram828_checked

private def box17503_7_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram823_right.bind (run row17503Orientation.signs 3 0xa19891a4a981))).map Grid.toRows)
private def box17503_7_gram829_run0 : Option (Grid 11) := box17503_7_gram829_run0Rows.map Grid.ofRows
private theorem box17503_7_gram829_run0_eq : (box17503_7_gram823_right.bind (run row17503Orientation.signs 3 0xa19891a4a981)) = box17503_7_gram829_run0 := by decide +kernel

private theorem box17503_7_gram829_run : box17503_7_gram823_right.bind (run row17503Orientation.signs 3 0xa19891a4a981) = box17503_7_gram829_run0 :=
  box17503_7_gram829_run0_eq

def box17503_7_gram829 : Tree 11 := .close 3 0xa19891a4a981
private theorem box17503_7_gram829_checked : box17503_7_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram823_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram829_run (by decide +kernel)

def box17503_7_gram823 : Tree 11 := .split 6 0xa94191a451a4a94153a891a8 1 8 (173097215861337) box17503_7_gram824 box17503_7_gram829
private theorem box17503_7_gram823_checked : box17503_7_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram821_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram823_run box17503_7_gram823_left_eq box17503_7_gram823_right_eq box17503_7_gram824_checked box17503_7_gram829_checked

def box17503_7_gram821 : Tree 11 := .split 2 0xa310a081 8 10 (-121628468289458) box17503_7_gram822 box17503_7_gram823
theorem box17503_7_gram821_checked : box17503_7_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram763_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram821_run box17503_7_gram821_left_eq box17503_7_gram821_right_eq box17503_7_gram822_checked box17503_7_gram823_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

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
private theorem box17503_7_gram344_run : box17503_7_gram330_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram330_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram330_right

private def box17503_7_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram330_right 0 0 1 10 (70943010843551) false).map Grid.toRows)
private def box17503_7_gram344_left : Option (Grid 11) := box17503_7_gram344_leftRows.map Grid.ofRows
private theorem box17503_7_gram344_left_eq : splitChild? row17503Orientation.signs box17503_7_gram330_right 0 0 1 10 (70943010843551) false = box17503_7_gram344_left := by decide +kernel

private def box17503_7_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram330_right 0 0 1 10 (70943010843551) true).map Grid.toRows)
private def box17503_7_gram344_right : Option (Grid 11) := box17503_7_gram344_rightRows.map Grid.ofRows
private theorem box17503_7_gram344_right_eq : splitChild? row17503Orientation.signs box17503_7_gram330_right 0 0 1 10 (70943010843551) true = box17503_7_gram344_right := by decide +kernel

private theorem box17503_7_gram345_run : box17503_7_gram344_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram344_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram344_left

private def box17503_7_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram344_left 0 0 8 10 (-70943010843553) false).map Grid.toRows)
private def box17503_7_gram345_left : Option (Grid 11) := box17503_7_gram345_leftRows.map Grid.ofRows
private theorem box17503_7_gram345_left_eq : splitChild? row17503Orientation.signs box17503_7_gram344_left 0 0 8 10 (-70943010843553) false = box17503_7_gram345_left := by decide +kernel

private def box17503_7_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram344_left 0 0 8 10 (-70943010843553) true).map Grid.toRows)
private def box17503_7_gram345_right : Option (Grid 11) := box17503_7_gram345_rightRows.map Grid.ofRows
private theorem box17503_7_gram345_right_eq : splitChild? row17503Orientation.signs box17503_7_gram344_left 0 0 8 10 (-70943010843553) true = box17503_7_gram345_right := by decide +kernel

private theorem box17503_7_gram346_run : box17503_7_gram345_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram345_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram345_left

private def box17503_7_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram345_left 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram346_left : Option (Grid 11) := box17503_7_gram346_leftRows.map Grid.ofRows
private theorem box17503_7_gram346_left_eq : splitChild? row17503Orientation.signs box17503_7_gram345_left 0 0 1 8 (173097215861337) false = box17503_7_gram346_left := by decide +kernel

private def box17503_7_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram345_left 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram346_right : Option (Grid 11) := box17503_7_gram346_rightRows.map Grid.ofRows
private theorem box17503_7_gram346_right_eq : splitChild? row17503Orientation.signs box17503_7_gram345_left 0 0 1 8 (173097215861337) true = box17503_7_gram346_right := by decide +kernel

private def box17503_7_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram346_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927691a49184a97475a184a174a197817481a251725184a075a871a851a85187a0879183708387a140a19381a08175a887a39183a083a3818031))).map Grid.toRows)
private def box17503_7_gram347_run0 : Option (Grid 11) := box17503_7_gram347_run0Rows.map Grid.ofRows
private theorem box17503_7_gram347_run0_eq : (box17503_7_gram346_left.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927691a49184a97475a184a174a197817481a251725184a075a871a851a85187a0879183708387a140a19381a08175a887a39183a083a3818031)) = box17503_7_gram347_run0 := by decide +kernel

private def box17503_7_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram347_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927691a49184a97475a184a174a197817481a251725184a075a871a851a85187a0879183708387a140a1))).map Grid.toRows)
private def box17503_7_gram347_run8 : Option (Grid 11) := box17503_7_gram347_run8Rows.map Grid.ofRows
private theorem box17503_7_gram347_run8_eq : (box17503_7_gram347_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927691a49184a97475a184a174a197817481a251725184a075a871a851a85187a0879183708387a140a1)) = box17503_7_gram347_run8 := by decide +kernel

private def box17503_7_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram347_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927691a49184a97475a184a174a197817481a251725184a075a8))).map Grid.toRows)
private def box17503_7_gram347_run16 : Option (Grid 11) := box17503_7_gram347_run16Rows.map Grid.ofRows
private theorem box17503_7_gram347_run16_eq : (box17503_7_gram347_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927691a49184a97475a184a174a197817481a251725184a075a8)) = box17503_7_gram347_run16 := by decide +kernel

private def box17503_7_gram347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram347_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927691a49184a97475a1))).map Grid.toRows)
private def box17503_7_gram347_run24 : Option (Grid 11) := box17503_7_gram347_run24Rows.map Grid.ofRows
private theorem box17503_7_gram347_run24_eq : (box17503_7_gram347_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a92121a05187927691a49184a97475a1)) = box17503_7_gram347_run24 := by decide +kernel

private def box17503_7_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram347_run24.bind (run row17503Orientation.signs 5 0x976297a192a1a2517251))).map Grid.toRows)
private def box17503_7_gram347_run32 : Option (Grid 11) := box17503_7_gram347_run32Rows.map Grid.ofRows
private theorem box17503_7_gram347_run32_eq : (box17503_7_gram347_run24.bind (run row17503Orientation.signs 5 0x976297a192a1a2517251)) = box17503_7_gram347_run32 := by decide +kernel

private theorem box17503_7_gram347_run : box17503_7_gram346_left.bind (run row17503Orientation.signs 37 0x976297a192a1a2517251a92121a05187927691a49184a97475a184a174a197817481a251725184a075a871a851a85187a0879183708387a140a19381a08175a887a39183a083a3818031) = box17503_7_gram347_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x976297a192a1a2517251a92121a05187927691a49184a97475a184a174a197817481a251725184a075a871a851a85187a0879183708387a140a19381a08175a887a39183a083a3818031 box17503_7_gram347_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x976297a192a1a2517251a92121a05187927691a49184a97475a184a174a197817481a251725184a075a871a851a85187a0879183708387a140a1 box17503_7_gram347_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x976297a192a1a2517251a92121a05187927691a49184a97475a184a174a197817481a251725184a075a8 box17503_7_gram347_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a1a2517251a92121a05187927691a49184a97475a1 box17503_7_gram347_run24_eq (box17503_7_gram347_run32_eq))))

def box17503_7_gram347 : Tree 11 := .close 37 0x976297a192a1a2517251a92121a05187927691a49184a97475a184a174a197817481a251725184a075a871a851a85187a0879183708387a140a19381a08175a887a39183a083a3818031
private theorem box17503_7_gram347_checked : box17503_7_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram346_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram347_run (by decide +kernel)

private def box17503_7_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram346_right.bind (run row17503Orientation.signs 8 0x40315183438175a853a851a887a3a08384a1a38184318031))).map Grid.toRows)
private def box17503_7_gram348_run0 : Option (Grid 11) := box17503_7_gram348_run0Rows.map Grid.ofRows
private theorem box17503_7_gram348_run0_eq : (box17503_7_gram346_right.bind (run row17503Orientation.signs 8 0x40315183438175a853a851a887a3a08384a1a38184318031)) = box17503_7_gram348_run0 := by decide +kernel

private def box17503_7_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram348_run0.bind (run row17503Orientation.signs 4 0x40315183438175a8))).map Grid.toRows)
private def box17503_7_gram348_run8 : Option (Grid 11) := box17503_7_gram348_run8Rows.map Grid.ofRows
private theorem box17503_7_gram348_run8_eq : (box17503_7_gram348_run0.bind (run row17503Orientation.signs 4 0x40315183438175a8)) = box17503_7_gram348_run8 := by decide +kernel

private theorem box17503_7_gram348_run : box17503_7_gram346_right.bind (run row17503Orientation.signs 12 0x40315183438175a853a851a887a3a08384a1a38184318031) = box17503_7_gram348_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x40315183438175a853a851a887a3a08384a1a38184318031 box17503_7_gram348_run0_eq (box17503_7_gram348_run8_eq)

private def box17503_7_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram348_run8 0 0 1 10 (58271646482075) false).map Grid.toRows)
private def box17503_7_gram348_left : Option (Grid 11) := box17503_7_gram348_leftRows.map Grid.ofRows
private theorem box17503_7_gram348_left_eq : splitChild? row17503Orientation.signs box17503_7_gram348_run8 0 0 1 10 (58271646482075) false = box17503_7_gram348_left := by decide +kernel

private def box17503_7_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram348_run8 0 0 1 10 (58271646482075) true).map Grid.toRows)
private def box17503_7_gram348_right : Option (Grid 11) := box17503_7_gram348_rightRows.map Grid.ofRows
private theorem box17503_7_gram348_right_eq : splitChild? row17503Orientation.signs box17503_7_gram348_run8 0 0 1 10 (58271646482075) true = box17503_7_gram348_right := by decide +kernel

private def box17503_7_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram348_left.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a051874296927697a4a97475a174a197817451a251725121a071a85187a087918387a175a154a1a25151a85187938487a375a184a1a381a081a041))).map Grid.toRows)
private def box17503_7_gram349_run0 : Option (Grid 11) := box17503_7_gram349_run0Rows.map Grid.ofRows
private theorem box17503_7_gram349_run0_eq : (box17503_7_gram348_left.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a051874296927697a4a97475a174a197817451a251725121a071a85187a087918387a175a154a1a25151a85187938487a375a184a1a381a081a041)) = box17503_7_gram349_run0 := by decide +kernel

private def box17503_7_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram349_run0.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a051874296927697a4a97475a174a197817451a251725121a071a85187a087918387a175a154a1a25151a8))).map Grid.toRows)
private def box17503_7_gram349_run8 : Option (Grid 11) := box17503_7_gram349_run8Rows.map Grid.ofRows
private theorem box17503_7_gram349_run8_eq : (box17503_7_gram349_run0.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a051874296927697a4a97475a174a197817451a251725121a071a85187a087918387a175a154a1a25151a8)) = box17503_7_gram349_run8 := by decide +kernel

private def box17503_7_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram349_run8.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a051874296927697a4a97475a174a197817451a251725121a071a8))).map Grid.toRows)
private def box17503_7_gram349_run16 : Option (Grid 11) := box17503_7_gram349_run16Rows.map Grid.ofRows
private theorem box17503_7_gram349_run16_eq : (box17503_7_gram349_run8.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a051874296927697a4a97475a174a197817451a251725121a071a8)) = box17503_7_gram349_run16 := by decide +kernel

private def box17503_7_gram349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram349_run16.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a051874296927697a4a974))).map Grid.toRows)
private def box17503_7_gram349_run24 : Option (Grid 11) := box17503_7_gram349_run24Rows.map Grid.ofRows
private theorem box17503_7_gram349_run24_eq : (box17503_7_gram349_run16.bind (run row17503Orientation.signs 8 0xa192a94292a142a1a251425121a051874296927697a4a974)) = box17503_7_gram349_run24 := by decide +kernel

private def box17503_7_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram349_run24.bind (run row17503Orientation.signs 4 0xa192a94292a142a1))).map Grid.toRows)
private def box17503_7_gram349_run32 : Option (Grid 11) := box17503_7_gram349_run32Rows.map Grid.ofRows
private theorem box17503_7_gram349_run32_eq : (box17503_7_gram349_run24.bind (run row17503Orientation.signs 4 0xa192a94292a142a1)) = box17503_7_gram349_run32 := by decide +kernel

private theorem box17503_7_gram349_run : box17503_7_gram348_left.bind (run row17503Orientation.signs 36 0xa192a94292a142a1a251425121a051874296927697a4a97475a174a197817451a251725121a071a85187a087918387a175a154a1a25151a85187938487a375a184a1a381a081a041) = box17503_7_gram349_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa192a94292a142a1a251425121a051874296927697a4a97475a174a197817451a251725121a071a85187a087918387a175a154a1a25151a85187938487a375a184a1a381a081a041 box17503_7_gram349_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa192a94292a142a1a251425121a051874296927697a4a97475a174a197817451a251725121a071a85187a087918387a175a154a1a25151a8 box17503_7_gram349_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa192a94292a142a1a251425121a051874296927697a4a97475a174a197817451a251725121a071a8 box17503_7_gram349_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa192a94292a142a1a251425121a051874296927697a4a974 box17503_7_gram349_run24_eq (box17503_7_gram349_run32_eq))))

def box17503_7_gram349 : Tree 11 := .close 36 0xa192a94292a142a1a251425121a051874296927697a4a97475a174a197817451a251725121a071a85187a087918387a175a154a1a25151a85187938487a375a184a1a381a081a041
private theorem box17503_7_gram349_checked : box17503_7_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram348_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram349_run (by decide +kernel)

private def box17503_7_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram348_right.bind (run row17503Orientation.signs 6 0x5183438153a884a1a381a371))).map Grid.toRows)
private def box17503_7_gram350_run0 : Option (Grid 11) := box17503_7_gram350_run0Rows.map Grid.ofRows
private theorem box17503_7_gram350_run0_eq : (box17503_7_gram348_right.bind (run row17503Orientation.signs 6 0x5183438153a884a1a381a371)) = box17503_7_gram350_run0 := by decide +kernel

private theorem box17503_7_gram350_run : box17503_7_gram348_right.bind (run row17503Orientation.signs 6 0x5183438153a884a1a381a371) = box17503_7_gram350_run0 :=
  box17503_7_gram350_run0_eq

private def box17503_7_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram350_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram350_left : Option (Grid 11) := box17503_7_gram350_leftRows.map Grid.ofRows
private theorem box17503_7_gram350_left_eq : splitChild? row17503Orientation.signs box17503_7_gram350_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram350_left := by decide +kernel

private def box17503_7_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram350_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram350_right : Option (Grid 11) := box17503_7_gram350_rightRows.map Grid.ofRows
private theorem box17503_7_gram350_right_eq : splitChild? row17503Orientation.signs box17503_7_gram350_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram350_right := by decide +kernel

private def box17503_7_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram350_left.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a09276a28591a2a2517251a94182a021a051879276a28597a4918374a17451725182a021a0a087938487a175a154a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram351_run0 : Option (Grid 11) := box17503_7_gram351_run0Rows.map Grid.ofRows
private theorem box17503_7_gram351_run0_eq : (box17503_7_gram350_left.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a09276a28591a2a2517251a94182a021a051879276a28597a4918374a17451725182a021a0a087938487a175a154a1a25151a8918487a384a1a381a081)) = box17503_7_gram351_run0 := by decide +kernel

private def box17503_7_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram351_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a09276a28591a2a2517251a94182a021a051879276a28597a4918374a17451725182a021a0a087938487a175a1))).map Grid.toRows)
private def box17503_7_gram351_run8 : Option (Grid 11) := box17503_7_gram351_run8Rows.map Grid.ofRows
private theorem box17503_7_gram351_run8_eq : (box17503_7_gram351_run0.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a09276a28591a2a2517251a94182a021a051879276a28597a4918374a17451725182a021a0a087938487a175a1)) = box17503_7_gram351_run8 := by decide +kernel

private def box17503_7_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram351_run8.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a09276a28591a2a2517251a94182a021a051879276a28597a4918374a1))).map Grid.toRows)
private def box17503_7_gram351_run16 : Option (Grid 11) := box17503_7_gram351_run16Rows.map Grid.ofRows
private theorem box17503_7_gram351_run16_eq : (box17503_7_gram351_run8.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a09276a28591a2a2517251a94182a021a051879276a28597a4918374a1)) = box17503_7_gram351_run16 := by decide +kernel

private def box17503_7_gram351_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram351_run16.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a09276a28591a2a2517251a941))).map Grid.toRows)
private def box17503_7_gram351_run24 : Option (Grid 11) := box17503_7_gram351_run24Rows.map Grid.ofRows
private theorem box17503_7_gram351_run24_eq : (box17503_7_gram351_run16.bind (run row17503Orientation.signs 8 0x976297a192a17251a941a92121a09276a28591a2a2517251a941)) = box17503_7_gram351_run24 := by decide +kernel

private def box17503_7_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram351_run24.bind (run row17503Orientation.signs 5 0x976297a192a17251a941))).map Grid.toRows)
private def box17503_7_gram351_run32 : Option (Grid 11) := box17503_7_gram351_run32Rows.map Grid.ofRows
private theorem box17503_7_gram351_run32_eq : (box17503_7_gram351_run24.bind (run row17503Orientation.signs 5 0x976297a192a17251a941)) = box17503_7_gram351_run32 := by decide +kernel

private theorem box17503_7_gram351_run : box17503_7_gram350_left.bind (run row17503Orientation.signs 37 0x976297a192a17251a941a92121a09276a28591a2a2517251a94182a021a051879276a28597a4918374a17451725182a021a0a087938487a175a154a1a25151a8918487a384a1a381a081) = box17503_7_gram351_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x976297a192a17251a941a92121a09276a28591a2a2517251a94182a021a051879276a28597a4918374a17451725182a021a0a087938487a175a154a1a25151a8918487a384a1a381a081 box17503_7_gram351_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x976297a192a17251a941a92121a09276a28591a2a2517251a94182a021a051879276a28597a4918374a17451725182a021a0a087938487a175a1 box17503_7_gram351_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x976297a192a17251a941a92121a09276a28591a2a2517251a94182a021a051879276a28597a4918374a1 box17503_7_gram351_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a17251a941a92121a09276a28591a2a2517251a941 box17503_7_gram351_run24_eq (box17503_7_gram351_run32_eq))))

def box17503_7_gram351 : Tree 11 := .close 37 0x976297a192a17251a941a92121a09276a28591a2a2517251a94182a021a051879276a28597a4918374a17451725182a021a0a087938487a175a154a1a25151a8918487a384a1a381a081
private theorem box17503_7_gram351_checked : box17503_7_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram350_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram351_run (by decide +kernel)

private def box17503_7_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram350_right.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a285a97474a19781725182a021a071a8a087918387a175a17451a25175a854a851a89384918487a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram352_run0 : Option (Grid 11) := box17503_7_gram352_run0Rows.map Grid.ofRows
private theorem box17503_7_gram352_run0_eq : (box17503_7_gram350_right.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a285a97474a19781725182a021a071a8a087918387a175a17451a25175a854a851a89384918487a384a1a381a081)) = box17503_7_gram352_run0 := by decide +kernel

private def box17503_7_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram352_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a285a97474a19781725182a021a071a8a087918387a175a17451a25175a8))).map Grid.toRows)
private def box17503_7_gram352_run8 : Option (Grid 11) := box17503_7_gram352_run8Rows.map Grid.ofRows
private theorem box17503_7_gram352_run8_eq : (box17503_7_gram352_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a285a97474a19781725182a021a071a8a087918387a175a17451a25175a8)) = box17503_7_gram352_run8 := by decide +kernel

private def box17503_7_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram352_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a285a97474a19781725182a021a0))).map Grid.toRows)
private def box17503_7_gram352_run16 : Option (Grid 11) := box17503_7_gram352_run16Rows.map Grid.ofRows
private theorem box17503_7_gram352_run16_eq : (box17503_7_gram352_run8.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a950879276a285a97474a19781725182a021a0)) = box17503_7_gram352_run16 := by decide +kernel

private def box17503_7_gram352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram352_run16.bind (run row17503Orientation.signs 7 0x92a1a251a92121a0512021a95087))).map Grid.toRows)
private def box17503_7_gram352_run24 : Option (Grid 11) := box17503_7_gram352_run24Rows.map Grid.ofRows
private theorem box17503_7_gram352_run24_eq : (box17503_7_gram352_run16.bind (run row17503Orientation.signs 7 0x92a1a251a92121a0512021a95087)) = box17503_7_gram352_run24 := by decide +kernel

private theorem box17503_7_gram352_run : box17503_7_gram350_right.bind (run row17503Orientation.signs 31 0x92a1a251a92121a0512021a950879276a285a97474a19781725182a021a071a8a087918387a175a17451a25175a854a851a89384918487a384a1a381a081) = box17503_7_gram352_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x92a1a251a92121a0512021a950879276a285a97474a19781725182a021a071a8a087918387a175a17451a25175a854a851a89384918487a384a1a381a081 box17503_7_gram352_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x92a1a251a92121a0512021a950879276a285a97474a19781725182a021a071a8a087918387a175a17451a25175a8 box17503_7_gram352_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x92a1a251a92121a0512021a950879276a285a97474a19781725182a021a0 box17503_7_gram352_run16_eq (box17503_7_gram352_run24_eq)))

def box17503_7_gram352 : Tree 11 := .close 31 0x92a1a251a92121a0512021a950879276a285a97474a19781725182a021a071a8a087918387a175a17451a25175a854a851a89384918487a384a1a381a081
private theorem box17503_7_gram352_checked : box17503_7_gram352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram350_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram352_run (by decide +kernel)

def box17503_7_gram350 : Tree 11 := .split 6 0x5183438153a884a1a381a371 8 10 (-83614375205029) box17503_7_gram351 box17503_7_gram352
private theorem box17503_7_gram350_checked : box17503_7_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram348_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram350_run box17503_7_gram350_left_eq box17503_7_gram350_right_eq box17503_7_gram351_checked box17503_7_gram352_checked

def box17503_7_gram348 : Tree 11 := .split 12 0x40315183438175a853a851a887a3a08384a1a38184318031 1 10 (58271646482075) box17503_7_gram349 box17503_7_gram350
private theorem box17503_7_gram348_checked : box17503_7_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram346_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram348_run box17503_7_gram348_left_eq box17503_7_gram348_right_eq box17503_7_gram349_checked box17503_7_gram350_checked

def box17503_7_gram346 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram347 box17503_7_gram348
private theorem box17503_7_gram346_checked : box17503_7_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram345_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram346_run box17503_7_gram346_left_eq box17503_7_gram346_right_eq box17503_7_gram347_checked box17503_7_gram348_checked

private def box17503_7_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram345_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_7_gram353_run0 : Option (Grid 11) := box17503_7_gram353_run0Rows.map Grid.ofRows
private theorem box17503_7_gram353_run0_eq : (box17503_7_gram345_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_7_gram353_run0 := by decide +kernel

private theorem box17503_7_gram353_run : box17503_7_gram345_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_7_gram353_run0 :=
  box17503_7_gram353_run0_eq

private def box17503_7_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram353_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram353_left : Option (Grid 11) := box17503_7_gram353_leftRows.map Grid.ofRows
private theorem box17503_7_gram353_left_eq : splitChild? row17503Orientation.signs box17503_7_gram353_run0 0 0 1 8 (173097215861337) false = box17503_7_gram353_left := by decide +kernel

private def box17503_7_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram353_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram353_right : Option (Grid 11) := box17503_7_gram353_rightRows.map Grid.ofRows
private theorem box17503_7_gram353_right_eq : splitChild? row17503Orientation.signs box17503_7_gram353_run0 0 0 1 8 (173097215861337) true = box17503_7_gram353_right := by decide +kernel

private def box17503_7_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram353_left.bind (run row17503Orientation.signs 8 0x807387a1703171a870a887a3a381a0818031))).map Grid.toRows)
private def box17503_7_gram354_run0 : Option (Grid 11) := box17503_7_gram354_run0Rows.map Grid.ofRows
private theorem box17503_7_gram354_run0_eq : (box17503_7_gram353_left.bind (run row17503Orientation.signs 8 0x807387a1703171a870a887a3a381a0818031)) = box17503_7_gram354_run0 := by decide +kernel

private def box17503_7_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram354_run0.bind (run row17503Orientation.signs 1 0x8073))).map Grid.toRows)
private def box17503_7_gram354_run8 : Option (Grid 11) := box17503_7_gram354_run8Rows.map Grid.ofRows
private theorem box17503_7_gram354_run8_eq : (box17503_7_gram354_run0.bind (run row17503Orientation.signs 1 0x8073)) = box17503_7_gram354_run8 := by decide +kernel

private theorem box17503_7_gram354_run : box17503_7_gram353_left.bind (run row17503Orientation.signs 9 0x807387a1703171a870a887a3a381a0818031) = box17503_7_gram354_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x807387a1703171a870a887a3a381a0818031 box17503_7_gram354_run0_eq (box17503_7_gram354_run8_eq)

def box17503_7_gram354 : Tree 11 := .close 9 0x807387a1703171a870a887a3a381a0818031
private theorem box17503_7_gram354_checked : box17503_7_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram353_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram354_run (by decide +kernel)

private def box17503_7_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram353_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a174819381a871a371a25171a851a884a7a187518791835183708387a17481938175a853a871a887a3918384a1a3818431))).map Grid.toRows)
private def box17503_7_gram355_run0 : Option (Grid 11) := box17503_7_gram355_run0Rows.map Grid.ofRows
private theorem box17503_7_gram355_run0_eq : (box17503_7_gram353_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a174819381a871a371a25171a851a884a7a187518791835183708387a17481938175a853a871a887a3918384a1a3818431)) = box17503_7_gram355_run0 := by decide +kernel

private def box17503_7_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram355_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a174819381a871a371a25171a851a884a7a187518791835183708387a174819381))).map Grid.toRows)
private def box17503_7_gram355_run8 : Option (Grid 11) := box17503_7_gram355_run8Rows.map Grid.ofRows
private theorem box17503_7_gram355_run8_eq : (box17503_7_gram355_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a174819381a871a371a25171a851a884a7a187518791835183708387a174819381)) = box17503_7_gram355_run8 := by decide +kernel

private def box17503_7_gram355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram355_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a174819381a871a371a25171a851a884a7))).map Grid.toRows)
private def box17503_7_gram355_run16 : Option (Grid 11) := box17503_7_gram355_run16Rows.map Grid.ofRows
private theorem box17503_7_gram355_run16_eq : (box17503_7_gram355_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a174819381a871a371a25171a851a884a7)) = box17503_7_gram355_run16 := by decide +kernel

private def box17503_7_gram355_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram355_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a1))).map Grid.toRows)
private def box17503_7_gram355_run24 : Option (Grid 11) := box17503_7_gram355_run24Rows.map Grid.ofRows
private theorem box17503_7_gram355_run24_eq : (box17503_7_gram355_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a1)) = box17503_7_gram355_run24 := by decide +kernel

private def box17503_7_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram355_run24.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a7))).map Grid.toRows)
private def box17503_7_gram355_run32 : Option (Grid 11) := box17503_7_gram355_run32Rows.map Grid.ofRows
private theorem box17503_7_gram355_run32_eq : (box17503_7_gram355_run24.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a7)) = box17503_7_gram355_run32 := by decide +kernel

private def box17503_7_gram355_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram355_run32.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9508792767285))).map Grid.toRows)
private def box17503_7_gram355_run40 : Option (Grid 11) := box17503_7_gram355_run40Rows.map Grid.ofRows
private theorem box17503_7_gram355_run40_eq : (box17503_7_gram355_run32.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9508792767285)) = box17503_7_gram355_run40 := by decide +kernel

private theorem box17503_7_gram355_run : box17503_7_gram353_right.bind (run row17503Orientation.signs 48 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a174819381a871a371a25171a851a884a7a187518791835183708387a17481938175a853a871a887a3918384a1a3818431) = box17503_7_gram355_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a174819381a871a371a25171a851a884a7a187518791835183708387a17481938175a853a871a887a3918384a1a3818431 box17503_7_gram355_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a174819381a871a371a25171a851a884a7a187518791835183708387a174819381 box17503_7_gram355_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a174819381a871a371a25171a851a884a7 box17503_7_gram355_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a1 box17503_7_gram355_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a7 box17503_7_gram355_run32_eq (box17503_7_gram355_run40_eq)))))

def box17503_7_gram355 : Tree 11 := .close 48 0xa25121a05120a21021a95087927672859184a97475a19781a25182a021a084a75187a08791849183a08375a184a174a174819381a871a371a25171a851a884a7a187518791835183708387a17481938175a853a871a887a3918384a1a3818431
private theorem box17503_7_gram355_checked : box17503_7_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram353_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram355_run (by decide +kernel)

def box17503_7_gram353 : Tree 11 := .split 2 0xa083a381 1 8 (173097215861337) box17503_7_gram354 box17503_7_gram355
private theorem box17503_7_gram353_checked : box17503_7_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram345_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram353_run box17503_7_gram353_left_eq box17503_7_gram353_right_eq box17503_7_gram354_checked box17503_7_gram355_checked

def box17503_7_gram345 : Tree 11 := .split 0 0x0 8 10 (-70943010843553) box17503_7_gram346 box17503_7_gram353
private theorem box17503_7_gram345_checked : box17503_7_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram344_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram345_run box17503_7_gram345_left_eq box17503_7_gram345_right_eq box17503_7_gram346_checked box17503_7_gram353_checked

private def box17503_7_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram344_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_7_gram356_run0 : Option (Grid 11) := box17503_7_gram356_run0Rows.map Grid.ofRows
private theorem box17503_7_gram356_run0_eq : (box17503_7_gram344_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_7_gram356_run0 := by decide +kernel

private theorem box17503_7_gram356_run : box17503_7_gram344_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_7_gram356_run0 :=
  box17503_7_gram356_run0_eq

private def box17503_7_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram356_run0 0 0 8 10 (-70943010843553) false).map Grid.toRows)
private def box17503_7_gram356_left : Option (Grid 11) := box17503_7_gram356_leftRows.map Grid.ofRows
private theorem box17503_7_gram356_left_eq : splitChild? row17503Orientation.signs box17503_7_gram356_run0 0 0 8 10 (-70943010843553) false = box17503_7_gram356_left := by decide +kernel

private def box17503_7_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram356_run0 0 0 8 10 (-70943010843553) true).map Grid.toRows)
private def box17503_7_gram356_right : Option (Grid 11) := box17503_7_gram356_rightRows.map Grid.ofRows
private theorem box17503_7_gram356_right_eq : splitChild? row17503Orientation.signs box17503_7_gram356_run0 0 0 8 10 (-70943010843553) true = box17503_7_gram356_right := by decide +kernel

private theorem box17503_7_gram357_run : box17503_7_gram356_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram356_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram356_left

private def box17503_7_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram356_left 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram357_left : Option (Grid 11) := box17503_7_gram357_leftRows.map Grid.ofRows
private theorem box17503_7_gram357_left_eq : splitChild? row17503Orientation.signs box17503_7_gram356_left 0 0 1 8 (173097215861337) false = box17503_7_gram357_left := by decide +kernel

private def box17503_7_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram356_left 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram357_right : Option (Grid 11) := box17503_7_gram357_rightRows.map Grid.ofRows
private theorem box17503_7_gram357_right_eq : splitChild? row17503Orientation.signs box17503_7_gram356_left 0 0 1 8 (173097215861337) true = box17503_7_gram357_right := by decide +kernel

private def box17503_7_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram357_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031))).map Grid.toRows)
private def box17503_7_gram358_run0 : Option (Grid 11) := box17503_7_gram358_run0Rows.map Grid.ofRows
private theorem box17503_7_gram358_run0_eq : (box17503_7_gram357_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031)) = box17503_7_gram358_run0 := by decide +kernel

private theorem box17503_7_gram358_run : box17503_7_gram357_left.bind (run row17503Orientation.signs 5 0x518353a8a083a3818031) = box17503_7_gram358_run0 :=
  box17503_7_gram358_run0_eq

private def box17503_7_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram358_run0 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram358_left : Option (Grid 11) := box17503_7_gram358_leftRows.map Grid.ofRows
private theorem box17503_7_gram358_left_eq : splitChild? row17503Orientation.signs box17503_7_gram358_run0 0 0 1 10 (83614375205027) false = box17503_7_gram358_left := by decide +kernel

private def box17503_7_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram358_run0 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram358_right : Option (Grid 11) := box17503_7_gram358_rightRows.map Grid.ofRows
private theorem box17503_7_gram358_right_eq : splitChild? row17503Orientation.signs box17503_7_gram358_run0 0 0 1 10 (83614375205027) true = box17503_7_gram358_right := by decide +kernel

private def box17503_7_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram358_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a07480a087918387a14081a25151a887a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram359_run0 : Option (Grid 11) := box17503_7_gram359_run0Rows.map Grid.ofRows
private theorem box17503_7_gram359_run0_eq : (box17503_7_gram358_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a07480a087918387a14081a25151a887a384a1a381a081)) = box17503_7_gram359_run0 := by decide +kernel

private def box17503_7_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram359_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a07480a0879183))).map Grid.toRows)
private def box17503_7_gram359_run8 : Option (Grid 11) := box17503_7_gram359_run8Rows.map Grid.ofRows
private theorem box17503_7_gram359_run8_eq : (box17503_7_gram359_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a07480a0879183)) = box17503_7_gram359_run8 := by decide +kernel

private def box17503_7_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram359_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a28572859184))).map Grid.toRows)
private def box17503_7_gram359_run16 : Option (Grid 11) := box17503_7_gram359_run16Rows.map Grid.ofRows
private theorem box17503_7_gram359_run16_eq : (box17503_7_gram359_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a28572859184)) = box17503_7_gram359_run16 := by decide +kernel

private theorem box17503_7_gram359_run : box17503_7_gram358_left.bind (run row17503Orientation.signs 22 0xa21021a99276a28572859184a97475a174a1978182a07480a087918387a14081a25151a887a384a1a381a081) = box17503_7_gram359_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a99276a28572859184a97475a174a1978182a07480a087918387a14081a25151a887a384a1a381a081 box17503_7_gram359_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a28572859184a97475a174a1978182a07480a0879183 box17503_7_gram359_run8_eq (box17503_7_gram359_run16_eq))

def box17503_7_gram359 : Tree 11 := .close 22 0xa21021a99276a28572859184a97475a174a1978182a07480a087918387a14081a25151a887a384a1a381a081
private theorem box17503_7_gram359_checked : box17503_7_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram358_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram359_run (by decide +kernel)

private def box17503_7_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram358_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0a28582a0518771a4918375a174a174819381a25151a85187a0879183708387a175a1938175a8918487a384a1a081a371))).map Grid.toRows)
private def box17503_7_gram360_run0 : Option (Grid 11) := box17503_7_gram360_run0Rows.map Grid.ofRows
private theorem box17503_7_gram360_run0_eq : (box17503_7_gram358_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0a28582a0518771a4918375a174a174819381a25151a85187a0879183708387a175a1938175a8918487a384a1a081a371)) = box17503_7_gram360_run0 := by decide +kernel

private def box17503_7_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram360_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0a28582a0518771a4918375a174a174819381a25151a85187a0879183708387a1))).map Grid.toRows)
private def box17503_7_gram360_run8 : Option (Grid 11) := box17503_7_gram360_run8Rows.map Grid.ofRows
private theorem box17503_7_gram360_run8_eq : (box17503_7_gram360_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0a28582a0518771a4918375a174a174819381a25151a85187a0879183708387a1)) = box17503_7_gram360_run8 := by decide +kernel

private def box17503_7_gram360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram360_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0a28582a0518771a4918375a174a17481))).map Grid.toRows)
private def box17503_7_gram360_run16 : Option (Grid 11) := box17503_7_gram360_run16Rows.map Grid.ofRows
private theorem box17503_7_gram360_run16_eq : (box17503_7_gram360_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0a28582a0518771a4918375a174a17481)) = box17503_7_gram360_run16 := by decide +kernel

private def box17503_7_gram360_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram360_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0))).map Grid.toRows)
private def box17503_7_gram360_run24 : Option (Grid 11) := box17503_7_gram360_run24Rows.map Grid.ofRows
private theorem box17503_7_gram360_run24_eq : (box17503_7_gram360_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0)) = box17503_7_gram360_run24 := by decide +kernel

private def box17503_7_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram360_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a285))).map Grid.toRows)
private def box17503_7_gram360_run32 : Option (Grid 11) := box17503_7_gram360_run32Rows.map Grid.ofRows
private theorem box17503_7_gram360_run32_eq : (box17503_7_gram360_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a285)) = box17503_7_gram360_run32 := by decide +kernel

private def box17503_7_gram360_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram360_run32.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92121a042989276a28591a2))).map Grid.toRows)
private def box17503_7_gram360_run40 : Option (Grid 11) := box17503_7_gram360_run40Rows.map Grid.ofRows
private theorem box17503_7_gram360_run40_eq : (box17503_7_gram360_run32.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92121a042989276a28591a2)) = box17503_7_gram360_run40 := by decide +kernel

private def box17503_7_gram360_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram360_run40.bind (run row17503Orientation.signs 3 0xa94292a142a1))).map Grid.toRows)
private def box17503_7_gram360_run48 : Option (Grid 11) := box17503_7_gram360_run48Rows.map Grid.ofRows
private theorem box17503_7_gram360_run48_eq : (box17503_7_gram360_run40.bind (run row17503Orientation.signs 3 0xa94292a142a1)) = box17503_7_gram360_run48 := by decide +kernel

private theorem box17503_7_gram360_run : box17503_7_gram358_right.bind (run row17503Orientation.signs 51 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0a28582a0518771a4918375a174a174819381a25151a85187a0879183708387a175a1938175a8918487a384a1a081a371) = box17503_7_gram360_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0a28582a0518771a4918375a174a174819381a25151a85187a0879183708387a175a1938175a8918487a384a1a081a371 box17503_7_gram360_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0a28582a0518771a4918375a174a174819381a25151a85187a0879183708387a1 box17503_7_gram360_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0a28582a0518771a4918375a174a17481 box17503_7_gram360_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0 box17503_7_gram360_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a285 box17503_7_gram360_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa94292a142a1a291a941a92121a042989276a28591a2 box17503_7_gram360_run40_eq (box17503_7_gram360_run48_eq))))))

def box17503_7_gram360 : Tree 11 := .close 51 0xa94292a142a1a291a941a92121a042989276a28591a292a172a19781425182a021a09276a2857285a974918375a154a19781938182a0a28582a0518771a4918375a174a174819381a25151a85187a0879183708387a175a1938175a8918487a384a1a081a371
private theorem box17503_7_gram360_checked : box17503_7_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram358_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram360_run (by decide +kernel)

def box17503_7_gram358 : Tree 11 := .split 5 0x518353a8a083a3818031 1 10 (83614375205027) box17503_7_gram359 box17503_7_gram360
private theorem box17503_7_gram358_checked : box17503_7_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram357_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram358_run box17503_7_gram358_left_eq box17503_7_gram358_right_eq box17503_7_gram359_checked box17503_7_gram360_checked

private def box17503_7_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram357_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_7_gram361_run0 : Option (Grid 11) := box17503_7_gram361_run0Rows.map Grid.ofRows
private theorem box17503_7_gram361_run0_eq : (box17503_7_gram357_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_7_gram361_run0 := by decide +kernel

private theorem box17503_7_gram361_run : box17503_7_gram357_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_7_gram361_run0 :=
  box17503_7_gram361_run0_eq

private def box17503_7_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram361_run0 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram361_left : Option (Grid 11) := box17503_7_gram361_leftRows.map Grid.ofRows
private theorem box17503_7_gram361_left_eq : splitChild? row17503Orientation.signs box17503_7_gram361_run0 0 0 1 10 (83614375205027) false = box17503_7_gram361_left := by decide +kernel

private def box17503_7_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram361_run0 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram361_right : Option (Grid 11) := box17503_7_gram361_rightRows.map Grid.ofRows
private theorem box17503_7_gram361_right_eq : splitChild? row17503Orientation.signs box17503_7_gram361_run0 0 0 1 10 (83614375205027) true = box17503_7_gram361_right := by decide +kernel

private theorem box17503_7_gram362_run : box17503_7_gram361_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram361_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram361_left

private def box17503_7_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram361_left 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram362_left : Option (Grid 11) := box17503_7_gram362_leftRows.map Grid.ofRows
private theorem box17503_7_gram362_left_eq : splitChild? row17503Orientation.signs box17503_7_gram361_left 0 0 8 10 (-83614375205029) false = box17503_7_gram362_left := by decide +kernel

private def box17503_7_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram361_left 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram362_right : Option (Grid 11) := box17503_7_gram362_rightRows.map Grid.ofRows
private theorem box17503_7_gram362_right_eq : splitChild? row17503Orientation.signs box17503_7_gram361_left 0 0 8 10 (-83614375205029) true = box17503_7_gram362_right := by decide +kernel

private def box17503_7_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram362_left.bind (run row17503Orientation.signs 8 0x97a475a174a17451a25151a8518375a154a175a853a851a8a08384a1a381))).map Grid.toRows)
private def box17503_7_gram363_run0 : Option (Grid 11) := box17503_7_gram363_run0Rows.map Grid.ofRows
private theorem box17503_7_gram363_run0_eq : (box17503_7_gram362_left.bind (run row17503Orientation.signs 8 0x97a475a174a17451a25151a8518375a154a175a853a851a8a08384a1a381)) = box17503_7_gram363_run0 := by decide +kernel

private def box17503_7_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram363_run0.bind (run row17503Orientation.signs 7 0x97a475a174a17451a25151a85183))).map Grid.toRows)
private def box17503_7_gram363_run8 : Option (Grid 11) := box17503_7_gram363_run8Rows.map Grid.ofRows
private theorem box17503_7_gram363_run8_eq : (box17503_7_gram363_run0.bind (run row17503Orientation.signs 7 0x97a475a174a17451a25151a85183)) = box17503_7_gram363_run8 := by decide +kernel

private theorem box17503_7_gram363_run : box17503_7_gram362_left.bind (run row17503Orientation.signs 15 0x97a475a174a17451a25151a8518375a154a175a853a851a8a08384a1a381) = box17503_7_gram363_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x97a475a174a17451a25151a8518375a154a175a853a851a8a08384a1a381 box17503_7_gram363_run0_eq (box17503_7_gram363_run8_eq)

private def box17503_7_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram363_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram363_left : Option (Grid 11) := box17503_7_gram363_leftRows.map Grid.ofRows
private theorem box17503_7_gram363_left_eq : splitChild? row17503Orientation.signs box17503_7_gram363_run8 0 0 1 8 (185376935159826) false = box17503_7_gram363_left := by decide +kernel

private def box17503_7_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram363_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram363_right : Option (Grid 11) := box17503_7_gram363_rightRows.map Grid.ofRows
private theorem box17503_7_gram363_right_eq : splitChild? row17503Orientation.signs box17503_7_gram363_run8 0 0 1 8 (185376935159826) true = box17503_7_gram363_right := by decide +kernel

private def box17503_7_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram363_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a9814381725182a021a053a851a89384918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram364_run0 : Option (Grid 11) := box17503_7_gram364_run0Rows.map Grid.ofRows
private theorem box17503_7_gram364_run0_eq : (box17503_7_gram363_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a9814381725182a021a053a851a89384918484a1a3814381a0818031)) = box17503_7_gram364_run0 := by decide +kernel

private def box17503_7_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram364_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a9814381725182a021a053a8))).map Grid.toRows)
private def box17503_7_gram364_run8 : Option (Grid 11) := box17503_7_gram364_run8Rows.map Grid.ofRows
private theorem box17503_7_gram364_run8_eq : (box17503_7_gram364_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a9814381725182a021a053a8)) = box17503_7_gram364_run8 := by decide +kernel

private def box17503_7_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram364_run8.bind (run row17503Orientation.signs 3 0x927692859543))).map Grid.toRows)
private def box17503_7_gram364_run16 : Option (Grid 11) := box17503_7_gram364_run16Rows.map Grid.ofRows
private theorem box17503_7_gram364_run16_eq : (box17503_7_gram364_run8.bind (run row17503Orientation.signs 3 0x927692859543)) = box17503_7_gram364_run16 := by decide +kernel

private theorem box17503_7_gram364_run : box17503_7_gram363_left.bind (run row17503Orientation.signs 19 0x92769285954397a154a1a9814381725182a021a053a851a89384918484a1a3814381a0818031) = box17503_7_gram364_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x92769285954397a154a1a9814381725182a021a053a851a89384918484a1a3814381a0818031 box17503_7_gram364_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x92769285954397a154a1a9814381725182a021a053a8 box17503_7_gram364_run8_eq (box17503_7_gram364_run16_eq))

def box17503_7_gram364 : Tree 11 := .close 19 0x92769285954397a154a1a9814381725182a021a053a851a89384918484a1a3814381a0818031
private theorem box17503_7_gram364_checked : box17503_7_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram363_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram364_run (by decide +kernel)

private def box17503_7_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram363_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a17251a94182a021a091a8918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram365_run0 : Option (Grid 11) := box17503_7_gram365_run0Rows.map Grid.ofRows
private theorem box17503_7_gram365_run0_eq : (box17503_7_gram363_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a17251a94182a021a091a8918484a1a0818031)) = box17503_7_gram365_run0 := by decide +kernel

private def box17503_7_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram365_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a17251))).map Grid.toRows)
private def box17503_7_gram365_run8 : Option (Grid 11) := box17503_7_gram365_run8Rows.map Grid.ofRows
private theorem box17503_7_gram365_run8_eq : (box17503_7_gram365_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a17251)) = box17503_7_gram365_run8 := by decide +kernel

private theorem box17503_7_gram365_run : box17503_7_gram363_right.bind (run row17503Orientation.signs 14 0xa21021a99276a28597a17251a94182a021a091a8918484a1a0818031) = box17503_7_gram365_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a28597a17251a94182a021a091a8918484a1a0818031 box17503_7_gram365_run0_eq (box17503_7_gram365_run8_eq)

def box17503_7_gram365 : Tree 11 := .close 14 0xa21021a99276a28597a17251a94182a021a091a8918484a1a0818031
private theorem box17503_7_gram365_checked : box17503_7_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram363_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram365_run (by decide +kernel)

def box17503_7_gram363 : Tree 11 := .split 15 0x97a475a174a17451a25151a8518375a154a175a853a851a8a08384a1a381 1 8 (185376935159826) box17503_7_gram364 box17503_7_gram365
private theorem box17503_7_gram363_checked : box17503_7_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram362_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram363_run box17503_7_gram363_left_eq box17503_7_gram363_right_eq box17503_7_gram364_checked box17503_7_gram365_checked

private def box17503_7_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram362_right.bind (run row17503Orientation.signs 8 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a97474a17251425182a021a0a28597a471a474a1745182a0a087708387a175a154a1a081a25151a8918487a3a08384a1a381))).map Grid.toRows)
private def box17503_7_gram366_run0 : Option (Grid 11) := box17503_7_gram366_run0Rows.map Grid.ofRows
private theorem box17503_7_gram366_run0_eq : (box17503_7_gram362_right.bind (run row17503Orientation.signs 8 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a97474a17251425182a021a0a28597a471a474a1745182a0a087708387a175a154a1a081a25151a8918487a3a08384a1a381)) = box17503_7_gram366_run0 := by decide +kernel

private def box17503_7_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram366_run0.bind (run row17503Orientation.signs 8 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a97474a17251425182a021a0a28597a471a474a1745182a0a087708387a175a154a1))).map Grid.toRows)
private def box17503_7_gram366_run8 : Option (Grid 11) := box17503_7_gram366_run8Rows.map Grid.ofRows
private theorem box17503_7_gram366_run8_eq : (box17503_7_gram366_run0.bind (run row17503Orientation.signs 8 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a97474a17251425182a021a0a28597a471a474a1745182a0a087708387a175a154a1)) = box17503_7_gram366_run8 := by decide +kernel

private def box17503_7_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram366_run8.bind (run row17503Orientation.signs 8 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a97474a17251425182a021a0a28597a471a4))).map Grid.toRows)
private def box17503_7_gram366_run16 : Option (Grid 11) := box17503_7_gram366_run16Rows.map Grid.ofRows
private theorem box17503_7_gram366_run16_eq : (box17503_7_gram366_run8.bind (run row17503Orientation.signs 8 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a97474a17251425182a021a0a28597a471a4)) = box17503_7_gram366_run16 := by decide +kernel

private def box17503_7_gram366_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram366_run16.bind (run row17503Orientation.signs 8 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a974))).map Grid.toRows)
private def box17503_7_gram366_run24 : Option (Grid 11) := box17503_7_gram366_run24Rows.map Grid.ofRows
private theorem box17503_7_gram366_run24_eq : (box17503_7_gram366_run16.bind (run row17503Orientation.signs 8 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a974)) = box17503_7_gram366_run24 := by decide +kernel

private def box17503_7_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram366_run24.bind (run row17503Orientation.signs 8 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2))).map Grid.toRows)
private def box17503_7_gram366_run32 : Option (Grid 11) := box17503_7_gram366_run32Rows.map Grid.ofRows
private theorem box17503_7_gram366_run32_eq : (box17503_7_gram366_run24.bind (run row17503Orientation.signs 8 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2)) = box17503_7_gram366_run32 := by decide +kernel

private def box17503_7_gram366_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram366_run32.bind (run row17503Orientation.signs 6 0xa941a92121a0a285829491a2))).map Grid.toRows)
private def box17503_7_gram366_run40 : Option (Grid 11) := box17503_7_gram366_run40Rows.map Grid.ofRows
private theorem box17503_7_gram366_run40_eq : (box17503_7_gram366_run32.bind (run row17503Orientation.signs 6 0xa941a92121a0a285829491a2)) = box17503_7_gram366_run40 := by decide +kernel

private theorem box17503_7_gram366_run : box17503_7_gram362_right.bind (run row17503Orientation.signs 46 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a97474a17251425182a021a0a28597a471a474a1745182a0a087708387a175a154a1a081a25151a8918487a3a08384a1a381) = box17503_7_gram366_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a97474a17251425182a021a0a28597a471a474a1745182a0a087708387a175a154a1a081a25151a8918487a3a08384a1a381 box17503_7_gram366_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a97474a17251425182a021a0a28597a471a474a1745182a0a087708387a175a154a1 box17503_7_gram366_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a97474a17251425182a021a0a28597a471a4 box17503_7_gram366_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a974 box17503_7_gram366_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2 box17503_7_gram366_run32_eq (box17503_7_gram366_run40_eq)))))

def box17503_7_gram366 : Tree 11 := .close 46 0xa941a92121a0a285829491a292a142a1a94121a042969276a28591a2a251725182a021a09276a28597a4a97474a17251425182a021a0a28597a471a474a1745182a0a087708387a175a154a1a081a25151a8918487a3a08384a1a381
private theorem box17503_7_gram366_checked : box17503_7_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram362_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram366_run (by decide +kernel)

def box17503_7_gram362 : Tree 11 := .split 0 0x0 8 10 (-83614375205029) box17503_7_gram363 box17503_7_gram366
private theorem box17503_7_gram362_checked : box17503_7_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram361_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram362_run box17503_7_gram362_left_eq box17503_7_gram362_right_eq box17503_7_gram363_checked box17503_7_gram366_checked

private def box17503_7_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram361_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_7_gram367_run0 : Option (Grid 11) := box17503_7_gram367_run0Rows.map Grid.ofRows
private theorem box17503_7_gram367_run0_eq : (box17503_7_gram361_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_7_gram367_run0 := by decide +kernel

private theorem box17503_7_gram367_run : box17503_7_gram361_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_7_gram367_run0 :=
  box17503_7_gram367_run0_eq

private def box17503_7_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram367_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram367_left : Option (Grid 11) := box17503_7_gram367_leftRows.map Grid.ofRows
private theorem box17503_7_gram367_left_eq : splitChild? row17503Orientation.signs box17503_7_gram367_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram367_left := by decide +kernel

private def box17503_7_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram367_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram367_right : Option (Grid 11) := box17503_7_gram367_rightRows.map Grid.ofRows
private theorem box17503_7_gram367_right_eq : splitChild? row17503Orientation.signs box17503_7_gram367_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram367_right := by decide +kernel

private def box17503_7_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram367_left.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381))).map Grid.toRows)
private def box17503_7_gram368_run0 : Option (Grid 11) := box17503_7_gram368_run0Rows.map Grid.ofRows
private theorem box17503_7_gram368_run0_eq : (box17503_7_gram367_left.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381)) = box17503_7_gram368_run0 := by decide +kernel

private theorem box17503_7_gram368_run : box17503_7_gram367_left.bind (run row17503Orientation.signs 5 0x54a151a8a08384a1a381) = box17503_7_gram368_run0 :=
  box17503_7_gram368_run0_eq

private def box17503_7_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram368_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram368_left : Option (Grid 11) := box17503_7_gram368_leftRows.map Grid.ofRows
private theorem box17503_7_gram368_left_eq : splitChild? row17503Orientation.signs box17503_7_gram368_run0 0 0 1 8 (185376935159826) false = box17503_7_gram368_left := by decide +kernel

private def box17503_7_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram368_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram368_right : Option (Grid 11) := box17503_7_gram368_rightRows.map Grid.ofRows
private theorem box17503_7_gram368_right_eq : splitChild? row17503Orientation.signs box17503_7_gram368_run0 0 0 1 8 (185376935159826) true = box17503_7_gram368_right := by decide +kernel

private def box17503_7_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram368_left.bind (run row17503Orientation.signs 8 0x9276928597a1725182a021a0a9859785954387a175a154a14381a25153a851a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram369_run0 : Option (Grid 11) := box17503_7_gram369_run0Rows.map Grid.ofRows
private theorem box17503_7_gram369_run0_eq : (box17503_7_gram368_left.bind (run row17503Orientation.signs 8 0x9276928597a1725182a021a0a9859785954387a175a154a14381a25153a851a89384918487a384a1a3814381a0818031)) = box17503_7_gram369_run0 := by decide +kernel

private def box17503_7_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram369_run0.bind (run row17503Orientation.signs 8 0x9276928597a1725182a021a0a9859785954387a175a154a14381a25153a851a8))).map Grid.toRows)
private def box17503_7_gram369_run8 : Option (Grid 11) := box17503_7_gram369_run8Rows.map Grid.ofRows
private theorem box17503_7_gram369_run8_eq : (box17503_7_gram369_run0.bind (run row17503Orientation.signs 8 0x9276928597a1725182a021a0a9859785954387a175a154a14381a25153a851a8)) = box17503_7_gram369_run8 := by decide +kernel

private def box17503_7_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram369_run8.bind (run row17503Orientation.signs 8 0x9276928597a1725182a021a0a9859785))).map Grid.toRows)
private def box17503_7_gram369_run16 : Option (Grid 11) := box17503_7_gram369_run16Rows.map Grid.ofRows
private theorem box17503_7_gram369_run16_eq : (box17503_7_gram369_run8.bind (run row17503Orientation.signs 8 0x9276928597a1725182a021a0a9859785)) = box17503_7_gram369_run16 := by decide +kernel

private theorem box17503_7_gram369_run : box17503_7_gram368_left.bind (run row17503Orientation.signs 24 0x9276928597a1725182a021a0a9859785954387a175a154a14381a25153a851a89384918487a384a1a3814381a0818031) = box17503_7_gram369_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9276928597a1725182a021a0a9859785954387a175a154a14381a25153a851a89384918487a384a1a3814381a0818031 box17503_7_gram369_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9276928597a1725182a021a0a9859785954387a175a154a14381a25153a851a8 box17503_7_gram369_run8_eq (box17503_7_gram369_run16_eq))

def box17503_7_gram369 : Tree 11 := .close 24 0x9276928597a1725182a021a0a9859785954387a175a154a14381a25153a851a89384918487a384a1a3814381a0818031
private theorem box17503_7_gram369_checked : box17503_7_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram368_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram369_run (by decide +kernel)

private def box17503_7_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram368_right.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94121a091a8a98571a4954375a174a154a143817451a251215075a853a851a850a89384918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram370_run0 : Option (Grid 11) := box17503_7_gram370_run0Rows.map Grid.ofRows
private theorem box17503_7_gram370_run0_eq : (box17503_7_gram368_right.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94121a091a8a98571a4954375a174a154a143817451a251215075a853a851a850a89384918484a1a3814381a0818031)) = box17503_7_gram370_run0 := by decide +kernel

private def box17503_7_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram370_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94121a091a8a98571a4954375a174a154a143817451a251215075a853a851a8))).map Grid.toRows)
private def box17503_7_gram370_run8 : Option (Grid 11) := box17503_7_gram370_run8Rows.map Grid.ofRows
private theorem box17503_7_gram370_run8_eq : (box17503_7_gram370_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94121a091a8a98571a4954375a174a154a143817451a251215075a853a851a8)) = box17503_7_gram370_run8 := by decide +kernel

private def box17503_7_gram370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram370_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94121a091a8a98571a4954375a174a1))).map Grid.toRows)
private def box17503_7_gram370_run16 : Option (Grid 11) := box17503_7_gram370_run16Rows.map Grid.ofRows
private theorem box17503_7_gram370_run16_eq : (box17503_7_gram370_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a491a4a2517251a94121a091a8a98571a4954375a174a1)) = box17503_7_gram370_run16 := by decide +kernel

private def box17503_7_gram370_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram370_run16.bind (run row17503Orientation.signs 7 0x512021a9927697a491a4a2517251))).map Grid.toRows)
private def box17503_7_gram370_run24 : Option (Grid 11) := box17503_7_gram370_run24Rows.map Grid.ofRows
private theorem box17503_7_gram370_run24_eq : (box17503_7_gram370_run16.bind (run row17503Orientation.signs 7 0x512021a9927697a491a4a2517251)) = box17503_7_gram370_run24 := by decide +kernel

private theorem box17503_7_gram370_run : box17503_7_gram368_right.bind (run row17503Orientation.signs 31 0x512021a9927697a491a4a2517251a94121a091a8a98571a4954375a174a154a143817451a251215075a853a851a850a89384918484a1a3814381a0818031) = box17503_7_gram370_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x512021a9927697a491a4a2517251a94121a091a8a98571a4954375a174a154a143817451a251215075a853a851a850a89384918484a1a3814381a0818031 box17503_7_gram370_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x512021a9927697a491a4a2517251a94121a091a8a98571a4954375a174a154a143817451a251215075a853a851a8 box17503_7_gram370_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x512021a9927697a491a4a2517251a94121a091a8a98571a4954375a174a1 box17503_7_gram370_run16_eq (box17503_7_gram370_run24_eq)))

def box17503_7_gram370 : Tree 11 := .close 31 0x512021a9927697a491a4a2517251a94121a091a8a98571a4954375a174a154a143817451a251215075a853a851a850a89384918484a1a3814381a0818031
private theorem box17503_7_gram370_checked : box17503_7_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram368_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram370_run (by decide +kernel)

def box17503_7_gram368 : Tree 11 := .split 5 0x54a151a8a08384a1a381 1 8 (185376935159826) box17503_7_gram369 box17503_7_gram370
private theorem box17503_7_gram368_checked : box17503_7_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram367_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram368_run box17503_7_gram368_left_eq box17503_7_gram368_right_eq box17503_7_gram369_checked box17503_7_gram370_checked

private def box17503_7_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram367_right.bind (run row17503Orientation.signs 8 0xa08797a471a49183708387a174a1745187a575a154a1a25151a8))).map Grid.toRows)
private def box17503_7_gram371_run0 : Option (Grid 11) := box17503_7_gram371_run0Rows.map Grid.ofRows
private theorem box17503_7_gram371_run0_eq : (box17503_7_gram367_right.bind (run row17503Orientation.signs 8 0xa08797a471a49183708387a174a1745187a575a154a1a25151a8)) = box17503_7_gram371_run0 := by decide +kernel

private def box17503_7_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram371_run0.bind (run row17503Orientation.signs 5 0xa08797a471a491837083))).map Grid.toRows)
private def box17503_7_gram371_run8 : Option (Grid 11) := box17503_7_gram371_run8Rows.map Grid.ofRows
private theorem box17503_7_gram371_run8_eq : (box17503_7_gram371_run0.bind (run row17503Orientation.signs 5 0xa08797a471a491837083)) = box17503_7_gram371_run8 := by decide +kernel

private theorem box17503_7_gram371_run : box17503_7_gram367_right.bind (run row17503Orientation.signs 13 0xa08797a471a49183708387a174a1745187a575a154a1a25151a8) = box17503_7_gram371_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa08797a471a49183708387a174a1745187a575a154a1a25151a8 box17503_7_gram371_run0_eq (box17503_7_gram371_run8_eq)

private def box17503_7_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram371_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram371_left : Option (Grid 11) := box17503_7_gram371_leftRows.map Grid.ofRows
private theorem box17503_7_gram371_left_eq : splitChild? row17503Orientation.signs box17503_7_gram371_run8 0 0 1 8 (185376935159826) false = box17503_7_gram371_left := by decide +kernel

private def box17503_7_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram371_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram371_right : Option (Grid 11) := box17503_7_gram371_rightRows.map Grid.ofRows
private theorem box17503_7_gram371_right_eq : splitChild? row17503Orientation.signs box17503_7_gram371_run8 0 0 1 8 (185376935159826) true = box17503_7_gram371_right := by decide +kernel

private def box17503_7_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram371_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a142a1a981978193814381a2517251425182a0215053a851a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram372_run0 : Option (Grid 11) := box17503_7_gram372_run0Rows.map Grid.ofRows
private theorem box17503_7_gram372_run0_eq : (box17503_7_gram371_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a142a1a981978193814381a2517251425182a0215053a851a850a89184918387a184a1a3819381a0818031)) = box17503_7_gram372_run0 := by decide +kernel

private def box17503_7_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram372_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a142a1a981978193814381a2517251425182a0215053a851a850a8))).map Grid.toRows)
private def box17503_7_gram372_run8 : Option (Grid 11) := box17503_7_gram372_run8Rows.map Grid.ofRows
private theorem box17503_7_gram372_run8_eq : (box17503_7_gram372_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a142a1a981978193814381a2517251425182a0215053a851a850a8)) = box17503_7_gram372_run8 := by decide +kernel

private def box17503_7_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram372_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a142a1a981978193814381))).map Grid.toRows)
private def box17503_7_gram372_run16 : Option (Grid 11) := box17503_7_gram372_run16Rows.map Grid.ofRows
private theorem box17503_7_gram372_run16_eq : (box17503_7_gram372_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a142a1a981978193814381)) = box17503_7_gram372_run16 := by decide +kernel

private def box17503_7_gram372_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram372_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285))).map Grid.toRows)
private def box17503_7_gram372_run24 : Option (Grid 11) := box17503_7_gram372_run24Rows.map Grid.ofRows
private theorem box17503_7_gram372_run24_eq : (box17503_7_gram372_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a2859285)) = box17503_7_gram372_run24 := by decide +kernel

private theorem box17503_7_gram372_run : box17503_7_gram371_left.bind (run row17503Orientation.signs 31 0x429882a742a772969276a2859285954397a154a142a1a981978193814381a2517251425182a0215053a851a850a89184918387a184a1a3819381a0818031) = box17503_7_gram372_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x429882a742a772969276a2859285954397a154a142a1a981978193814381a2517251425182a0215053a851a850a89184918387a184a1a3819381a0818031 box17503_7_gram372_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x429882a742a772969276a2859285954397a154a142a1a981978193814381a2517251425182a0215053a851a850a8 box17503_7_gram372_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x429882a742a772969276a2859285954397a154a142a1a981978193814381 box17503_7_gram372_run16_eq (box17503_7_gram372_run24_eq)))

def box17503_7_gram372 : Tree 11 := .close 31 0x429882a742a772969276a2859285954397a154a142a1a981978193814381a2517251425182a0215053a851a850a89184918387a184a1a3819381a0818031
private theorem box17503_7_gram372_checked : box17503_7_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram371_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram372_run (by decide +kernel)

private def box17503_7_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram371_right.bind (run row17503Orientation.signs 8 0x512021a99276a28597a17251a94182a021a091a851a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_7_gram373_run0 : Option (Grid 11) := box17503_7_gram373_run0Rows.map Grid.ofRows
private theorem box17503_7_gram373_run0_eq : (box17503_7_gram371_right.bind (run row17503Orientation.signs 8 0x512021a99276a28597a17251a94182a021a091a851a850a8918484a1a0818031)) = box17503_7_gram373_run0 := by decide +kernel

private def box17503_7_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram373_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28597a17251a94182a0))).map Grid.toRows)
private def box17503_7_gram373_run8 : Option (Grid 11) := box17503_7_gram373_run8Rows.map Grid.ofRows
private theorem box17503_7_gram373_run8_eq : (box17503_7_gram373_run0.bind (run row17503Orientation.signs 8 0x512021a99276a28597a17251a94182a0)) = box17503_7_gram373_run8 := by decide +kernel

private theorem box17503_7_gram373_run : box17503_7_gram371_right.bind (run row17503Orientation.signs 16 0x512021a99276a28597a17251a94182a021a091a851a850a8918484a1a0818031) = box17503_7_gram373_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x512021a99276a28597a17251a94182a021a091a851a850a8918484a1a0818031 box17503_7_gram373_run0_eq (box17503_7_gram373_run8_eq)

def box17503_7_gram373 : Tree 11 := .close 16 0x512021a99276a28597a17251a94182a021a091a851a850a8918484a1a0818031
private theorem box17503_7_gram373_checked : box17503_7_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram371_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram373_run (by decide +kernel)

def box17503_7_gram371 : Tree 11 := .split 13 0xa08797a471a49183708387a174a1745187a575a154a1a25151a8 1 8 (185376935159826) box17503_7_gram372 box17503_7_gram373
private theorem box17503_7_gram371_checked : box17503_7_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram367_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram371_run box17503_7_gram371_left_eq box17503_7_gram371_right_eq box17503_7_gram372_checked box17503_7_gram373_checked

def box17503_7_gram367 : Tree 11 := .split 1 0x51a4 8 10 (-83614375205029) box17503_7_gram368 box17503_7_gram371
private theorem box17503_7_gram367_checked : box17503_7_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram361_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram367_run box17503_7_gram367_left_eq box17503_7_gram367_right_eq box17503_7_gram368_checked box17503_7_gram371_checked

def box17503_7_gram361 : Tree 11 := .split 2 0x84318031 1 10 (83614375205027) box17503_7_gram362 box17503_7_gram367
private theorem box17503_7_gram361_checked : box17503_7_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram357_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram361_run box17503_7_gram361_left_eq box17503_7_gram361_right_eq box17503_7_gram362_checked box17503_7_gram367_checked

def box17503_7_gram357 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram358 box17503_7_gram361
private theorem box17503_7_gram357_checked : box17503_7_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram356_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram357_run box17503_7_gram357_left_eq box17503_7_gram357_right_eq box17503_7_gram358_checked box17503_7_gram361_checked

private theorem box17503_7_gram374_run : box17503_7_gram356_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram356_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram356_right

private def box17503_7_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram356_right 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram374_left : Option (Grid 11) := box17503_7_gram374_leftRows.map Grid.ofRows
private theorem box17503_7_gram374_left_eq : splitChild? row17503Orientation.signs box17503_7_gram356_right 0 0 1 8 (173097215861337) false = box17503_7_gram374_left := by decide +kernel

private def box17503_7_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram356_right 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram374_right : Option (Grid 11) := box17503_7_gram374_rightRows.map Grid.ofRows
private theorem box17503_7_gram374_right_eq : splitChild? row17503Orientation.signs box17503_7_gram356_right 0 0 1 8 (173097215861337) true = box17503_7_gram374_right := by decide +kernel

private def box17503_7_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram374_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a071a8a087a28587a140a1745182a0a08787a575a154a1a25151a870a85183a08153a887a3a083a3818031))).map Grid.toRows)
private def box17503_7_gram375_run0 : Option (Grid 11) := box17503_7_gram375_run0Rows.map Grid.ofRows
private theorem box17503_7_gram375_run0_eq : (box17503_7_gram374_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a071a8a087a28587a140a1745182a0a08787a575a154a1a25151a870a85183a08153a887a3a083a3818031)) = box17503_7_gram375_run0 := by decide +kernel

private def box17503_7_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram375_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a071a8a087a28587a140a1745182a0a08787a575a154a1a25151a8))).map Grid.toRows)
private def box17503_7_gram375_run8 : Option (Grid 11) := box17503_7_gram375_run8Rows.map Grid.ofRows
private theorem box17503_7_gram375_run8_eq : (box17503_7_gram375_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a071a8a087a28587a140a1745182a0a08787a575a154a1a25151a8)) = box17503_7_gram375_run8 := by decide +kernel

private def box17503_7_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram375_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a071a8a087a28587a140a1))).map Grid.toRows)
private def box17503_7_gram375_run16 : Option (Grid 11) := box17503_7_gram375_run16Rows.map Grid.ofRows
private theorem box17503_7_gram375_run16_eq : (box17503_7_gram375_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a071a8a087a28587a140a1)) = box17503_7_gram375_run16 := by decide +kernel

private def box17503_7_gram375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram375_run16.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a19781))).map Grid.toRows)
private def box17503_7_gram375_run24 : Option (Grid 11) := box17503_7_gram375_run24Rows.map Grid.ofRows
private theorem box17503_7_gram375_run24_eq : (box17503_7_gram375_run16.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a19781)) = box17503_7_gram375_run24 := by decide +kernel

private theorem box17503_7_gram375_run : box17503_7_gram374_left.bind (run row17503Orientation.signs 32 0x21a99276a28572859184a97474a1978184a082a021a071a8a087a28587a140a1745182a0a08787a575a154a1a25151a870a85183a08153a887a3a083a3818031) = box17503_7_gram375_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21a99276a28572859184a97474a1978184a082a021a071a8a087a28587a140a1745182a0a08787a575a154a1a25151a870a85183a08153a887a3a083a3818031 box17503_7_gram375_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21a99276a28572859184a97474a1978184a082a021a071a8a087a28587a140a1745182a0a08787a575a154a1a25151a8 box17503_7_gram375_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21a99276a28572859184a97474a1978184a082a021a071a8a087a28587a140a1 box17503_7_gram375_run16_eq (box17503_7_gram375_run24_eq)))

def box17503_7_gram375 : Tree 11 := .close 32 0x21a99276a28572859184a97474a1978184a082a021a071a8a087a28587a140a1745182a0a08787a575a154a1a25151a870a85183a08153a887a3a083a3818031
private theorem box17503_7_gram375_checked : box17503_7_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram374_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram375_run (by decide +kernel)

private def box17503_7_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram374_right.bind (run row17503Orientation.signs 4 0xa083a38184318031))).map Grid.toRows)
private def box17503_7_gram376_run0 : Option (Grid 11) := box17503_7_gram376_run0Rows.map Grid.ofRows
private theorem box17503_7_gram376_run0_eq : (box17503_7_gram374_right.bind (run row17503Orientation.signs 4 0xa083a38184318031)) = box17503_7_gram376_run0 := by decide +kernel

private theorem box17503_7_gram376_run : box17503_7_gram374_right.bind (run row17503Orientation.signs 4 0xa083a38184318031) = box17503_7_gram376_run0 :=
  box17503_7_gram376_run0_eq

private def box17503_7_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram376_run0 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram376_left : Option (Grid 11) := box17503_7_gram376_leftRows.map Grid.ofRows
private theorem box17503_7_gram376_left_eq : splitChild? row17503Orientation.signs box17503_7_gram376_run0 0 0 1 10 (83614375205027) false = box17503_7_gram376_left := by decide +kernel

private def box17503_7_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram376_run0 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram376_right : Option (Grid 11) := box17503_7_gram376_rightRows.map Grid.ofRows
private theorem box17503_7_gram376_right_eq : splitChild? row17503Orientation.signs box17503_7_gram376_run0 0 0 1 10 (83614375205027) true = box17503_7_gram376_right := by decide +kernel

private def box17503_7_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram376_left.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a051879184a97475a1a25121a0518797a475a174a17481a25175a871a851a85187a08787a175a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_7_gram377_run0 : Option (Grid 11) := box17503_7_gram377_run0Rows.map Grid.ofRows
private theorem box17503_7_gram377_run0_eq : (box17503_7_gram376_left.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a051879184a97475a1a25121a0518797a475a174a17481a25175a871a851a85187a08787a175a887a384a1a381a081a371)) = box17503_7_gram377_run0 := by decide +kernel

private def box17503_7_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram377_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a051879184a97475a1a25121a0518797a475a174a17481a25175a871a851a85187))).map Grid.toRows)
private def box17503_7_gram377_run8 : Option (Grid 11) := box17503_7_gram377_run8Rows.map Grid.ofRows
private theorem box17503_7_gram377_run8_eq : (box17503_7_gram377_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a051879184a97475a1a25121a0518797a475a174a17481a25175a871a851a85187)) = box17503_7_gram377_run8 := by decide +kernel

private def box17503_7_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram377_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a051879184a97475a1a25121a0518797a4))).map Grid.toRows)
private def box17503_7_gram377_run16 : Option (Grid 11) := box17503_7_gram377_run16Rows.map Grid.ofRows
private theorem box17503_7_gram377_run16_eq : (box17503_7_gram377_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a051879184a97475a1a25121a0518797a4)) = box17503_7_gram377_run16 := by decide +kernel

private def box17503_7_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram377_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a0))).map Grid.toRows)
private def box17503_7_gram377_run24 : Option (Grid 11) := box17503_7_gram377_run24Rows.map Grid.ofRows
private theorem box17503_7_gram377_run24_eq : (box17503_7_gram377_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a0)) = box17503_7_gram377_run24 := by decide +kernel

private def box17503_7_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram377_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276728591a2a251))).map Grid.toRows)
private def box17503_7_gram377_run32 : Option (Grid 11) := box17503_7_gram377_run32Rows.map Grid.ofRows
private theorem box17503_7_gram377_run32_eq : (box17503_7_gram377_run24.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09276728591a2a251)) = box17503_7_gram377_run32 := by decide +kernel

private def box17503_7_gram377_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram377_run32.bind (run row17503Orientation.signs 2 0x976297a1))).map Grid.toRows)
private def box17503_7_gram377_run40 : Option (Grid 11) := box17503_7_gram377_run40Rows.map Grid.ofRows
private theorem box17503_7_gram377_run40_eq : (box17503_7_gram377_run32.bind (run row17503Orientation.signs 2 0x976297a1)) = box17503_7_gram377_run40 := by decide +kernel

private theorem box17503_7_gram377_run : box17503_7_gram376_left.bind (run row17503Orientation.signs 42 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a051879184a97475a1a25121a0518797a475a174a17481a25175a871a851a85187a08787a175a887a384a1a381a081a371) = box17503_7_gram377_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a051879184a97475a1a25121a0518797a475a174a17481a25175a871a851a85187a08787a175a887a384a1a381a081a371 box17503_7_gram377_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a051879184a97475a1a25121a0518797a475a174a17481a25175a871a851a85187 box17503_7_gram377_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a051879184a97475a1a25121a0518797a4 box17503_7_gram377_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a0 box17503_7_gram377_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x976297a192a1a941a92121a09276728591a2a251 box17503_7_gram377_run32_eq (box17503_7_gram377_run40_eq)))))

def box17503_7_gram377 : Tree 11 := .close 42 0x976297a192a1a941a92121a09276728591a2a25182a021a09276728575a1a25182a021a051879184a97475a1a25121a0518797a475a174a17481a25175a871a851a85187a08787a175a887a384a1a381a081a371
private theorem box17503_7_gram377_checked : box17503_7_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram376_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram377_run (by decide +kernel)

private def box17503_7_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram376_right.bind (run row17503Orientation.signs 4 0x54a151a851a4a371))).map Grid.toRows)
private def box17503_7_gram378_run0 : Option (Grid 11) := box17503_7_gram378_run0Rows.map Grid.ofRows
private theorem box17503_7_gram378_run0_eq : (box17503_7_gram376_right.bind (run row17503Orientation.signs 4 0x54a151a851a4a371)) = box17503_7_gram378_run0 := by decide +kernel

private theorem box17503_7_gram378_run : box17503_7_gram376_right.bind (run row17503Orientation.signs 4 0x54a151a851a4a371) = box17503_7_gram378_run0 :=
  box17503_7_gram378_run0_eq

private def box17503_7_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram378_run0 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram378_left : Option (Grid 11) := box17503_7_gram378_leftRows.map Grid.ofRows
private theorem box17503_7_gram378_left_eq : splitChild? row17503Orientation.signs box17503_7_gram378_run0 0 0 8 10 (-58271646482077) false = box17503_7_gram378_left := by decide +kernel

private def box17503_7_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram378_run0 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram378_right : Option (Grid 11) := box17503_7_gram378_rightRows.map Grid.ofRows
private theorem box17503_7_gram378_right_eq : splitChild? row17503Orientation.signs box17503_7_gram378_run0 0 0 8 10 (-58271646482077) true = box17503_7_gram378_right := by decide +kernel

private def box17503_7_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram378_left.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a064a7a08797a4708387a174a187a571a475a174a154a17451a25175a853a851a8918487a384a1a081))).map Grid.toRows)
private def box17503_7_gram379_run0 : Option (Grid 11) := box17503_7_gram379_run0Rows.map Grid.ofRows
private theorem box17503_7_gram379_run0_eq : (box17503_7_gram378_left.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a064a7a08797a4708387a174a187a571a475a174a154a17451a25175a853a851a8918487a384a1a081)) = box17503_7_gram379_run0 := by decide +kernel

private def box17503_7_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram379_run0.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a064a7a08797a4708387a174a187a571a475a174a154a17451))).map Grid.toRows)
private def box17503_7_gram379_run8 : Option (Grid 11) := box17503_7_gram379_run8Rows.map Grid.ofRows
private theorem box17503_7_gram379_run8_eq : (box17503_7_gram379_run0.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a064a7a08797a4708387a174a187a571a475a174a154a17451)) = box17503_7_gram379_run8 := by decide +kernel

private def box17503_7_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram379_run8.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a064a7a08797a47083))).map Grid.toRows)
private def box17503_7_gram379_run16 : Option (Grid 11) := box17503_7_gram379_run16Rows.map Grid.ofRows
private theorem box17503_7_gram379_run16_eq : (box17503_7_gram379_run8.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a064a7a08797a47083)) = box17503_7_gram379_run16 := by decide +kernel

private def box17503_7_gram379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram379_run16.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_7_gram379_run24 : Option (Grid 11) := box17503_7_gram379_run24Rows.map Grid.ofRows
private theorem box17503_7_gram379_run24_eq : (box17503_7_gram379_run16.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285)) = box17503_7_gram379_run24 := by decide +kernel

private def box17503_7_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram379_run24.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_7_gram379_run32 : Option (Grid 11) := box17503_7_gram379_run32Rows.map Grid.ofRows
private theorem box17503_7_gram379_run32_eq : (box17503_7_gram379_run24.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285)) = box17503_7_gram379_run32 := by decide +kernel

private def box17503_7_gram379_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram379_run32.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_7_gram379_run40 : Option (Grid 11) := box17503_7_gram379_run40Rows.map Grid.ofRows
private theorem box17503_7_gram379_run40_eq : (box17503_7_gram379_run32.bind (run row17503Orientation.signs 8 0xa2859183938182a0a28582a0a28582a0a285)) = box17503_7_gram379_run40 := by decide +kernel

private def box17503_7_gram379_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram379_run40.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_7_gram379_run48 : Option (Grid 11) := box17503_7_gram379_run48Rows.map Grid.ofRows
private theorem box17503_7_gram379_run48_eq : (box17503_7_gram379_run40.bind (run row17503Orientation.signs 1 0xa285)) = box17503_7_gram379_run48 := by decide +kernel

private theorem box17503_7_gram379_run : box17503_7_gram378_left.bind (run row17503Orientation.signs 49 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a064a7a08797a4708387a174a187a571a475a174a154a17451a25175a853a851a8918487a384a1a081) = box17503_7_gram379_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a064a7a08797a4708387a174a187a571a475a174a154a17451a25175a853a851a8918487a384a1a081 box17503_7_gram379_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a064a7a08797a4708387a174a187a571a475a174a154a17451 box17503_7_gram379_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a064a7a08797a47083 box17503_7_gram379_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285 box17503_7_gram379_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a285 box17503_7_gram379_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa2859183938182a0a28582a0a28582a0a285 box17503_7_gram379_run40_eq (box17503_7_gram379_run48_eq))))))

private def box17503_7_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram379_run48 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram379_left : Option (Grid 11) := box17503_7_gram379_leftRows.map Grid.ofRows
private theorem box17503_7_gram379_left_eq : splitChild? row17503Orientation.signs box17503_7_gram379_run48 0 0 1 8 (185376935159826) false = box17503_7_gram379_left := by decide +kernel

private def box17503_7_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram379_run48 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram379_right : Option (Grid 11) := box17503_7_gram379_rightRows.map Grid.ofRows
private theorem box17503_7_gram379_right_eq : splitChild? row17503Orientation.signs box17503_7_gram379_run48 0 0 1 8 (185376935159826) true = box17503_7_gram379_right := by decide +kernel

private def box17503_7_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram379_left.bind (run row17503Orientation.signs 8 0x905295a192a190a1a981a2519031a92121a051a850a8a0879276a28591849183954387a184a1978193814381a0817251803182a021a0))).map Grid.toRows)
private def box17503_7_gram380_run0 : Option (Grid 11) := box17503_7_gram380_run0Rows.map Grid.ofRows
private theorem box17503_7_gram380_run0_eq : (box17503_7_gram379_left.bind (run row17503Orientation.signs 8 0x905295a192a190a1a981a2519031a92121a051a850a8a0879276a28591849183954387a184a1978193814381a0817251803182a021a0)) = box17503_7_gram380_run0 := by decide +kernel

private def box17503_7_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram380_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a1a981a2519031a92121a051a850a8a0879276a28591849183954387a184a1))).map Grid.toRows)
private def box17503_7_gram380_run8 : Option (Grid 11) := box17503_7_gram380_run8Rows.map Grid.ofRows
private theorem box17503_7_gram380_run8_eq : (box17503_7_gram380_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a1a981a2519031a92121a051a850a8a0879276a28591849183954387a184a1)) = box17503_7_gram380_run8 := by decide +kernel

private def box17503_7_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram380_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a1a981a2519031a92121a051a850a8))).map Grid.toRows)
private def box17503_7_gram380_run16 : Option (Grid 11) := box17503_7_gram380_run16Rows.map Grid.ofRows
private theorem box17503_7_gram380_run16_eq : (box17503_7_gram380_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a1a981a2519031a92121a051a850a8)) = box17503_7_gram380_run16 := by decide +kernel

private def box17503_7_gram380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram380_run16.bind (run row17503Orientation.signs 3 0x905295a192a1))).map Grid.toRows)
private def box17503_7_gram380_run24 : Option (Grid 11) := box17503_7_gram380_run24Rows.map Grid.ofRows
private theorem box17503_7_gram380_run24_eq : (box17503_7_gram380_run16.bind (run row17503Orientation.signs 3 0x905295a192a1)) = box17503_7_gram380_run24 := by decide +kernel

private theorem box17503_7_gram380_run : box17503_7_gram379_left.bind (run row17503Orientation.signs 27 0x905295a192a190a1a981a2519031a92121a051a850a8a0879276a28591849183954387a184a1978193814381a0817251803182a021a0) = box17503_7_gram380_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905295a192a190a1a981a2519031a92121a051a850a8a0879276a28591849183954387a184a1978193814381a0817251803182a021a0 box17503_7_gram380_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905295a192a190a1a981a2519031a92121a051a850a8a0879276a28591849183954387a184a1 box17503_7_gram380_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905295a192a190a1a981a2519031a92121a051a850a8 box17503_7_gram380_run16_eq (box17503_7_gram380_run24_eq)))

def box17503_7_gram380 : Tree 11 := .close 27 0x905295a192a190a1a981a2519031a92121a051a850a8a0879276a28591849183954387a184a1978193814381a0817251803182a021a0
private theorem box17503_7_gram380_checked : box17503_7_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram379_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram380_run (by decide +kernel)

private def box17503_7_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram379_right.bind (run row17503Orientation.signs 8 0x917697a491a4619491a29762615292a16571a941a92121a051a89276a28561949184918384a1a0817251803182a021a0))).map Grid.toRows)
private def box17503_7_gram381_run0 : Option (Grid 11) := box17503_7_gram381_run0Rows.map Grid.ofRows
private theorem box17503_7_gram381_run0_eq : (box17503_7_gram379_right.bind (run row17503Orientation.signs 8 0x917697a491a4619491a29762615292a16571a941a92121a051a89276a28561949184918384a1a0817251803182a021a0)) = box17503_7_gram381_run0 := by decide +kernel

private def box17503_7_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram381_run0.bind (run row17503Orientation.signs 8 0x917697a491a4619491a29762615292a16571a941a92121a051a89276a2856194))).map Grid.toRows)
private def box17503_7_gram381_run8 : Option (Grid 11) := box17503_7_gram381_run8Rows.map Grid.ofRows
private theorem box17503_7_gram381_run8_eq : (box17503_7_gram381_run0.bind (run row17503Orientation.signs 8 0x917697a491a4619491a29762615292a16571a941a92121a051a89276a2856194)) = box17503_7_gram381_run8 := by decide +kernel

private def box17503_7_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram381_run8.bind (run row17503Orientation.signs 8 0x917697a491a4619491a29762615292a1))).map Grid.toRows)
private def box17503_7_gram381_run16 : Option (Grid 11) := box17503_7_gram381_run16Rows.map Grid.ofRows
private theorem box17503_7_gram381_run16_eq : (box17503_7_gram381_run8.bind (run row17503Orientation.signs 8 0x917697a491a4619491a29762615292a1)) = box17503_7_gram381_run16 := by decide +kernel

private theorem box17503_7_gram381_run : box17503_7_gram379_right.bind (run row17503Orientation.signs 24 0x917697a491a4619491a29762615292a16571a941a92121a051a89276a28561949184918384a1a0817251803182a021a0) = box17503_7_gram381_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x917697a491a4619491a29762615292a16571a941a92121a051a89276a28561949184918384a1a0817251803182a021a0 box17503_7_gram381_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x917697a491a4619491a29762615292a16571a941a92121a051a89276a2856194 box17503_7_gram381_run8_eq (box17503_7_gram381_run16_eq))

def box17503_7_gram381 : Tree 11 := .close 24 0x917697a491a4619491a29762615292a16571a941a92121a051a89276a28561949184918384a1a0817251803182a021a0
private theorem box17503_7_gram381_checked : box17503_7_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram379_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram381_run (by decide +kernel)

def box17503_7_gram379 : Tree 11 := .split 49 0xa2859183938182a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a2859183938182a0a285918382a0a28582a064a7a08797a4708387a174a187a571a475a174a154a17451a25175a853a851a8918487a384a1a081 1 8 (185376935159826) box17503_7_gram380 box17503_7_gram381
private theorem box17503_7_gram379_checked : box17503_7_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram378_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram379_run box17503_7_gram379_left_eq box17503_7_gram379_right_eq box17503_7_gram380_checked box17503_7_gram381_checked

private def box17503_7_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram378_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0a28582a0a28597a49184918374a182a075a871a850a8a08787a175a140a17451a25175a851a8a08787a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram382_run0 : Option (Grid 11) := box17503_7_gram382_run0Rows.map Grid.ofRows
private theorem box17503_7_gram382_run0_eq : (box17503_7_gram378_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0a28582a0a28597a49184918374a182a075a871a850a8a08787a175a140a17451a25175a851a8a08787a384a1a381a081)) = box17503_7_gram382_run0 := by decide +kernel

private def box17503_7_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram382_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0a28582a0a28597a49184918374a182a075a871a850a8a08787a175a140a17451))).map Grid.toRows)
private def box17503_7_gram382_run8 : Option (Grid 11) := box17503_7_gram382_run8Rows.map Grid.ofRows
private theorem box17503_7_gram382_run8_eq : (box17503_7_gram382_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0a28582a0a28597a49184918374a182a075a871a850a8a08787a175a140a17451)) = box17503_7_gram382_run8 := by decide +kernel

private def box17503_7_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram382_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0a28582a0a28597a49184918374a182a0))).map Grid.toRows)
private def box17503_7_gram382_run16 : Option (Grid 11) := box17503_7_gram382_run16Rows.map Grid.ofRows
private theorem box17503_7_gram382_run16_eq : (box17503_7_gram382_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0a28582a0a28597a49184918374a182a0)) = box17503_7_gram382_run16 := by decide +kernel

private def box17503_7_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram382_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0))).map Grid.toRows)
private def box17503_7_gram382_run24 : Option (Grid 11) := box17503_7_gram382_run24Rows.map Grid.ofRows
private theorem box17503_7_gram382_run24_eq : (box17503_7_gram382_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0)) = box17503_7_gram382_run24 := by decide +kernel

private def box17503_7_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram382_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a2a94182a0))).map Grid.toRows)
private def box17503_7_gram382_run32 : Option (Grid 11) := box17503_7_gram382_run32Rows.map Grid.ofRows
private theorem box17503_7_gram382_run32_eq : (box17503_7_gram382_run24.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a28591a2a94182a0)) = box17503_7_gram382_run32 := by decide +kernel

private def box17503_7_gram382_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram382_run32.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_7_gram382_run40 : Option (Grid 11) := box17503_7_gram382_run40Rows.map Grid.ofRows
private theorem box17503_7_gram382_run40_eq : (box17503_7_gram382_run32.bind (run row17503Orientation.signs 1 0x8094)) = box17503_7_gram382_run40 := by decide +kernel

private theorem box17503_7_gram382_run : box17503_7_gram378_right.bind (run row17503Orientation.signs 41 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0a28582a0a28597a49184918374a182a075a871a850a8a08787a175a140a17451a25175a851a8a08787a384a1a381a081) = box17503_7_gram382_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0a28582a0a28597a49184918374a182a075a871a850a8a08787a175a140a17451a25175a851a8a08787a384a1a381a081 box17503_7_gram382_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0a28582a0a28597a49184918374a182a075a871a850a8a08787a175a140a17451 box17503_7_gram382_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0a28582a0a28597a49184918374a182a0 box17503_7_gram382_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0 box17503_7_gram382_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a941a28591a2a94182a0 box17503_7_gram382_run32_eq (box17503_7_gram382_run40_eq)))))

def box17503_7_gram382 : Tree 11 := .close 41 0x809490a2905292a1a941a28591a2a94182a021a09276a285728591839381904182a0a28582a0a28597a49184918374a182a075a871a850a8a08787a175a140a17451a25175a851a8a08787a384a1a381a081
private theorem box17503_7_gram382_checked : box17503_7_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram378_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram382_run (by decide +kernel)

def box17503_7_gram378 : Tree 11 := .split 4 0x54a151a851a4a371 8 10 (-58271646482077) box17503_7_gram379 box17503_7_gram382
private theorem box17503_7_gram378_checked : box17503_7_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram376_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram378_run box17503_7_gram378_left_eq box17503_7_gram378_right_eq box17503_7_gram379_checked box17503_7_gram382_checked

def box17503_7_gram376 : Tree 11 := .split 4 0xa083a38184318031 1 10 (83614375205027) box17503_7_gram377 box17503_7_gram378
private theorem box17503_7_gram376_checked : box17503_7_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram374_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram376_run box17503_7_gram376_left_eq box17503_7_gram376_right_eq box17503_7_gram377_checked box17503_7_gram378_checked

def box17503_7_gram374 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram375 box17503_7_gram376
private theorem box17503_7_gram374_checked : box17503_7_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram356_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram374_run box17503_7_gram374_left_eq box17503_7_gram374_right_eq box17503_7_gram375_checked box17503_7_gram376_checked

def box17503_7_gram356 : Tree 11 := .split 2 0x51a4a371 8 10 (-70943010843553) box17503_7_gram357 box17503_7_gram374
private theorem box17503_7_gram356_checked : box17503_7_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram344_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram356_run box17503_7_gram356_left_eq box17503_7_gram356_right_eq box17503_7_gram357_checked box17503_7_gram374_checked

def box17503_7_gram344 : Tree 11 := .split 0 0x0 1 10 (70943010843551) box17503_7_gram345 box17503_7_gram356
theorem box17503_7_gram344_checked : box17503_7_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram330_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram344_run box17503_7_gram344_left_eq box17503_7_gram344_right_eq box17503_7_gram345_checked box17503_7_gram356_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

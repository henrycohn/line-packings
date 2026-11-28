module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram248_run : box17503_5_gram220_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram220_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram220_right

private def box17503_5_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram220_right 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram248_left : Option (Grid 11) := box17503_5_gram248_leftRows.map Grid.ofRows
private theorem box17503_5_gram248_left_eq : splitChild? row17503Orientation.signs box17503_5_gram220_right 0 0 1 8 (172069478299726) false = box17503_5_gram248_left := by decide +kernel

private def box17503_5_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram220_right 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram248_right : Option (Grid 11) := box17503_5_gram248_rightRows.map Grid.ofRows
private theorem box17503_5_gram248_right_eq : splitChild? row17503Orientation.signs box17503_5_gram220_right 0 0 1 8 (172069478299726) true = box17503_5_gram248_right := by decide +kernel

private def box17503_5_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram248_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_5_gram249_run0 : Option (Grid 11) := box17503_5_gram249_run0Rows.map Grid.ofRows
private theorem box17503_5_gram249_run0_eq : (box17503_5_gram248_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_5_gram249_run0 := by decide +kernel

private theorem box17503_5_gram249_run : box17503_5_gram248_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_5_gram249_run0 :=
  box17503_5_gram249_run0_eq

private def box17503_5_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram249_run0 0 0 1 10 (81885787159368) false).map Grid.toRows)
private def box17503_5_gram249_left : Option (Grid 11) := box17503_5_gram249_leftRows.map Grid.ofRows
private theorem box17503_5_gram249_left_eq : splitChild? row17503Orientation.signs box17503_5_gram249_run0 0 0 1 10 (81885787159368) false = box17503_5_gram249_left := by decide +kernel

private def box17503_5_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram249_run0 0 0 1 10 (81885787159368) true).map Grid.toRows)
private def box17503_5_gram249_right : Option (Grid 11) := box17503_5_gram249_rightRows.map Grid.ofRows
private theorem box17503_5_gram249_right_eq : splitChild? row17503Orientation.signs box17503_5_gram249_run0 0 0 1 10 (81885787159368) true = box17503_5_gram249_right := by decide +kernel

private def box17503_5_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram249_left.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a175a175a851a887a3a381a081a371a041))).map Grid.toRows)
private def box17503_5_gram250_run0 : Option (Grid 11) := box17503_5_gram250_run0Rows.map Grid.ofRows
private theorem box17503_5_gram250_run0_eq : (box17503_5_gram249_left.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a175a175a851a887a3a381a081a371a041)) = box17503_5_gram250_run0 := by decide +kernel

private def box17503_5_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram250_run0.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a1))).map Grid.toRows)
private def box17503_5_gram250_run8 : Option (Grid 11) := box17503_5_gram250_run8Rows.map Grid.ofRows
private theorem box17503_5_gram250_run8_eq : (box17503_5_gram250_run0.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a1)) = box17503_5_gram250_run8 := by decide +kernel

private def box17503_5_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram250_run8.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4a97475a174a1725182a0518797a471a4))).map Grid.toRows)
private def box17503_5_gram250_run16 : Option (Grid 11) := box17503_5_gram250_run16Rows.map Grid.ofRows
private theorem box17503_5_gram250_run16_eq : (box17503_5_gram250_run8.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4a97475a174a1725182a0518797a471a4)) = box17503_5_gram250_run16 := by decide +kernel

private def box17503_5_gram250_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram250_run16.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4))).map Grid.toRows)
private def box17503_5_gram250_run24 : Option (Grid 11) := box17503_5_gram250_run24Rows.map Grid.ofRows
private theorem box17503_5_gram250_run24_eq : (box17503_5_gram250_run16.bind (run row17503Orientation.signs 8 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4)) = box17503_5_gram250_run24 := by decide +kernel

private def box17503_5_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram250_run24.bind (run row17503Orientation.signs 5 0xa941a92121a021a99276))).map Grid.toRows)
private def box17503_5_gram250_run32 : Option (Grid 11) := box17503_5_gram250_run32Rows.map Grid.ofRows
private theorem box17503_5_gram250_run32_eq : (box17503_5_gram250_run24.bind (run row17503Orientation.signs 5 0xa941a92121a021a99276)) = box17503_5_gram250_run32 := by decide +kernel

private theorem box17503_5_gram250_run : box17503_5_gram249_left.bind (run row17503Orientation.signs 37 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a175a175a851a887a3a381a081a371a041) = box17503_5_gram250_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a175a175a851a887a3a381a081a371a041 box17503_5_gram250_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a1 box17503_5_gram250_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4a97475a174a1725182a0518797a471a4 box17503_5_gram250_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4 box17503_5_gram250_run24_eq (box17503_5_gram250_run32_eq))))

def box17503_5_gram250 : Tree 11 := .close 37 0xa941a92121a021a99276a28591a2725182a021a09276a28597a4a97475a174a1725182a0518797a471a475a174a17481a25151a85187a08787a175a175a851a887a3a381a081a371a041
private theorem box17503_5_gram250_checked : box17503_5_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram249_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram250_run (by decide +kernel)

private def box17503_5_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram249_right.bind (run row17503Orientation.signs 4 0xa03151a4a381a371))).map Grid.toRows)
private def box17503_5_gram251_run0 : Option (Grid 11) := box17503_5_gram251_run0Rows.map Grid.ofRows
private theorem box17503_5_gram251_run0_eq : (box17503_5_gram249_right.bind (run row17503Orientation.signs 4 0xa03151a4a381a371)) = box17503_5_gram251_run0 := by decide +kernel

private theorem box17503_5_gram251_run : box17503_5_gram249_right.bind (run row17503Orientation.signs 4 0xa03151a4a381a371) = box17503_5_gram251_run0 :=
  box17503_5_gram251_run0_eq

private def box17503_5_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram251_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram251_left : Option (Grid 11) := box17503_5_gram251_leftRows.map Grid.ofRows
private theorem box17503_5_gram251_left_eq : splitChild? row17503Orientation.signs box17503_5_gram251_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram251_left := by decide +kernel

private def box17503_5_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram251_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram251_right : Option (Grid 11) := box17503_5_gram251_rightRows.map Grid.ofRows
private theorem box17503_5_gram251_right_eq : splitChild? row17503Orientation.signs box17503_5_gram251_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram251_right := by decide +kernel

private def box17503_5_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram251_left.bind (run row17503Orientation.signs 8 0x819491849183934242a121a0324042989276a28597a474a17251425182a021a0a28571a475a174a1745182a082a554a1a25151a85183438175a853a887a384a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram252_run0 : Option (Grid 11) := box17503_5_gram252_run0Rows.map Grid.ofRows
private theorem box17503_5_gram252_run0_eq : (box17503_5_gram251_left.bind (run row17503Orientation.signs 8 0x819491849183934242a121a0324042989276a28597a474a17251425182a021a0a28571a475a174a1745182a082a554a1a25151a85183438175a853a887a384a140a1a381a081)) = box17503_5_gram252_run0 := by decide +kernel

private def box17503_5_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram252_run0.bind (run row17503Orientation.signs 8 0x819491849183934242a121a0324042989276a28597a474a17251425182a021a0a28571a475a174a1745182a082a554a1a25151a85183))).map Grid.toRows)
private def box17503_5_gram252_run8 : Option (Grid 11) := box17503_5_gram252_run8Rows.map Grid.ofRows
private theorem box17503_5_gram252_run8_eq : (box17503_5_gram252_run0.bind (run row17503Orientation.signs 8 0x819491849183934242a121a0324042989276a28597a474a17251425182a021a0a28571a475a174a1745182a082a554a1a25151a85183)) = box17503_5_gram252_run8 := by decide +kernel

private def box17503_5_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram252_run8.bind (run row17503Orientation.signs 8 0x819491849183934242a121a0324042989276a28597a474a17251425182a021a0a28571a475a1))).map Grid.toRows)
private def box17503_5_gram252_run16 : Option (Grid 11) := box17503_5_gram252_run16Rows.map Grid.ofRows
private theorem box17503_5_gram252_run16_eq : (box17503_5_gram252_run8.bind (run row17503Orientation.signs 8 0x819491849183934242a121a0324042989276a28597a474a17251425182a021a0a28571a475a1)) = box17503_5_gram252_run16 := by decide +kernel

private def box17503_5_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram252_run16.bind (run row17503Orientation.signs 8 0x819491849183934242a121a0324042989276a28597a4))).map Grid.toRows)
private def box17503_5_gram252_run24 : Option (Grid 11) := box17503_5_gram252_run24Rows.map Grid.ofRows
private theorem box17503_5_gram252_run24_eq : (box17503_5_gram252_run16.bind (run row17503Orientation.signs 8 0x819491849183934242a121a0324042989276a28597a4)) = box17503_5_gram252_run24 := by decide +kernel

private def box17503_5_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram252_run24.bind (run row17503Orientation.signs 3 0x819491849183))).map Grid.toRows)
private def box17503_5_gram252_run32 : Option (Grid 11) := box17503_5_gram252_run32Rows.map Grid.ofRows
private theorem box17503_5_gram252_run32_eq : (box17503_5_gram252_run24.bind (run row17503Orientation.signs 3 0x819491849183)) = box17503_5_gram252_run32 := by decide +kernel

private theorem box17503_5_gram252_run : box17503_5_gram251_left.bind (run row17503Orientation.signs 35 0x819491849183934242a121a0324042989276a28597a474a17251425182a021a0a28571a475a174a1745182a082a554a1a25151a85183438175a853a887a384a140a1a381a081) = box17503_5_gram252_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x819491849183934242a121a0324042989276a28597a474a17251425182a021a0a28571a475a174a1745182a082a554a1a25151a85183438175a853a887a384a140a1a381a081 box17503_5_gram252_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x819491849183934242a121a0324042989276a28597a474a17251425182a021a0a28571a475a174a1745182a082a554a1a25151a85183 box17503_5_gram252_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x819491849183934242a121a0324042989276a28597a474a17251425182a021a0a28571a475a1 box17503_5_gram252_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x819491849183934242a121a0324042989276a28597a4 box17503_5_gram252_run24_eq (box17503_5_gram252_run32_eq))))

def box17503_5_gram252 : Tree 11 := .close 35 0x819491849183934242a121a0324042989276a28597a474a17251425182a021a0a28571a475a174a1745182a082a554a1a25151a85183438175a853a887a384a140a1a381a081
private theorem box17503_5_gram252_checked : box17503_5_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram251_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram252_run (by decide +kernel)

private def box17503_5_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram251_right.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a8429851879276a285728597a4a97475a174a1a37182a0a08797a471a4938487a174a174814381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_5_gram253_run0 : Option (Grid 11) := box17503_5_gram253_run0Rows.map Grid.ofRows
private theorem box17503_5_gram253_run0_eq : (box17503_5_gram251_right.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a8429851879276a285728597a4a97475a174a1a37182a0a08797a471a4938487a174a174814381a25151a8918487a384a1a381a081)) = box17503_5_gram253_run0 := by decide +kernel

private def box17503_5_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram253_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a8429851879276a285728597a4a97475a174a1a37182a0a08797a471a4938487a174a17481))).map Grid.toRows)
private def box17503_5_gram253_run8 : Option (Grid 11) := box17503_5_gram253_run8Rows.map Grid.ofRows
private theorem box17503_5_gram253_run8_eq : (box17503_5_gram253_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a8429851879276a285728597a4a97475a174a1a37182a0a08797a471a4938487a174a17481)) = box17503_5_gram253_run8 := by decide +kernel

private def box17503_5_gram253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram253_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a8429851879276a285728597a4a97475a174a1a371))).map Grid.toRows)
private def box17503_5_gram253_run16 : Option (Grid 11) := box17503_5_gram253_run16Rows.map Grid.ofRows
private theorem box17503_5_gram253_run16_eq : (box17503_5_gram253_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a8429851879276a285728597a4a97475a174a1a371)) = box17503_5_gram253_run16 := by decide +kernel

private def box17503_5_gram253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram253_run16.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a842985187))).map Grid.toRows)
private def box17503_5_gram253_run24 : Option (Grid 11) := box17503_5_gram253_run24Rows.map Grid.ofRows
private theorem box17503_5_gram253_run24_eq : (box17503_5_gram253_run16.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a842985187)) = box17503_5_gram253_run24 := by decide +kernel

private def box17503_5_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram253_run24.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285728582949543924354a192a142a1))).map Grid.toRows)
private def box17503_5_gram253_run32 : Option (Grid 11) := box17503_5_gram253_run32Rows.map Grid.ofRows
private theorem box17503_5_gram253_run32_eq : (box17503_5_gram253_run24.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285728582949543924354a192a142a1)) = box17503_5_gram253_run32 := by decide +kernel

private def box17503_5_gram253_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram253_run32.bind (run row17503Orientation.signs 5 0x429842a772969276a285))).map Grid.toRows)
private def box17503_5_gram253_run40 : Option (Grid 11) := box17503_5_gram253_run40Rows.map Grid.ofRows
private theorem box17503_5_gram253_run40_eq : (box17503_5_gram253_run32.bind (run row17503Orientation.signs 5 0x429842a772969276a285)) = box17503_5_gram253_run40 := by decide +kernel

private theorem box17503_5_gram253_run : box17503_5_gram251_right.bind (run row17503Orientation.signs 45 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a8429851879276a285728597a4a97475a174a1a37182a0a08797a471a4938487a174a174814381a25151a8918487a384a1a381a081) = box17503_5_gram253_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a8429851879276a285728597a4a97475a174a1a37182a0a08797a471a4938487a174a174814381a25151a8918487a384a1a381a081 box17503_5_gram253_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a8429851879276a285728597a4a97475a174a1a37182a0a08797a471a4938487a174a17481 box17503_5_gram253_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a8429851879276a285728597a4a97475a174a1a371 box17503_5_gram253_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a842985187 box17503_5_gram253_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x429842a772969276a2859285728582949543924354a192a142a1 box17503_5_gram253_run32_eq (box17503_5_gram253_run40_eq)))))

def box17503_5_gram253 : Tree 11 := .close 45 0x429842a772969276a2859285728582949543924354a192a142a182a042a021a0321021a953a8429851879276a285728597a4a97475a174a1a37182a0a08797a471a4938487a174a174814381a25151a8918487a384a1a381a081
private theorem box17503_5_gram253_checked : box17503_5_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram251_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram253_run (by decide +kernel)

def box17503_5_gram251 : Tree 11 := .split 4 0xa03151a4a381a371 8 10 (-107421595418692) box17503_5_gram252 box17503_5_gram253
private theorem box17503_5_gram251_checked : box17503_5_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram249_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram251_run box17503_5_gram251_left_eq box17503_5_gram251_right_eq box17503_5_gram252_checked box17503_5_gram253_checked

def box17503_5_gram249 : Tree 11 := .split 3 0x408184a18031 1 10 (81885787159368) box17503_5_gram250 box17503_5_gram251
private theorem box17503_5_gram249_checked : box17503_5_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram248_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram249_run box17503_5_gram249_left_eq box17503_5_gram249_right_eq box17503_5_gram250_checked box17503_5_gram251_checked

private def box17503_5_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram248_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_5_gram254_run0 : Option (Grid 11) := box17503_5_gram254_run0Rows.map Grid.ofRows
private theorem box17503_5_gram254_run0_eq : (box17503_5_gram248_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram254_run0 := by decide +kernel

private theorem box17503_5_gram254_run : box17503_5_gram248_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram254_run0 :=
  box17503_5_gram254_run0_eq

private def box17503_5_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram254_run0 0 0 1 10 (81885787159368) false).map Grid.toRows)
private def box17503_5_gram254_left : Option (Grid 11) := box17503_5_gram254_leftRows.map Grid.ofRows
private theorem box17503_5_gram254_left_eq : splitChild? row17503Orientation.signs box17503_5_gram254_run0 0 0 1 10 (81885787159368) false = box17503_5_gram254_left := by decide +kernel

private def box17503_5_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram254_run0 0 0 1 10 (81885787159368) true).map Grid.toRows)
private def box17503_5_gram254_right : Option (Grid 11) := box17503_5_gram254_rightRows.map Grid.ofRows
private theorem box17503_5_gram254_right_eq : splitChild? row17503Orientation.signs box17503_5_gram254_run0 0 0 1 10 (81885787159368) true = box17503_5_gram254_right := by decide +kernel

private theorem box17503_5_gram255_run : box17503_5_gram254_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram254_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram254_left

private def box17503_5_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram254_left 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram255_left : Option (Grid 11) := box17503_5_gram255_leftRows.map Grid.ofRows
private theorem box17503_5_gram255_left_eq : splitChild? row17503Orientation.signs box17503_5_gram254_left 0 0 8 10 (-107421595418692) false = box17503_5_gram255_left := by decide +kernel

private def box17503_5_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram254_left 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram255_right : Option (Grid 11) := box17503_5_gram255_rightRows.map Grid.ofRows
private theorem box17503_5_gram255_right_eq : splitChild? row17503Orientation.signs box17503_5_gram254_left 0 0 8 10 (-107421595418692) true = box17503_5_gram255_right := by decide +kernel

private def box17503_5_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram255_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_5_gram256_run0 : Option (Grid 11) := box17503_5_gram256_run0Rows.map Grid.ofRows
private theorem box17503_5_gram256_run0_eq : (box17503_5_gram255_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_5_gram256_run0 := by decide +kernel

private theorem box17503_5_gram256_run : box17503_5_gram255_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_5_gram256_run0 :=
  box17503_5_gram256_run0_eq

private def box17503_5_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram256_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram256_left : Option (Grid 11) := box17503_5_gram256_leftRows.map Grid.ofRows
private theorem box17503_5_gram256_left_eq : splitChild? row17503Orientation.signs box17503_5_gram256_run0 0 0 1 8 (184433201313025) false = box17503_5_gram256_left := by decide +kernel

private def box17503_5_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram256_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram256_right : Option (Grid 11) := box17503_5_gram256_rightRows.map Grid.ofRows
private theorem box17503_5_gram256_right_eq : splitChild? row17503Orientation.signs box17503_5_gram256_run0 0 0 1 8 (184433201313025) true = box17503_5_gram256_right := by decide +kernel

private def box17503_5_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram256_left.bind (run row17503Orientation.signs 8 0x512021a9927697a1a2517251a98051a8908475a190a1a94190312150512051a850a89384918484a1a0818031))).map Grid.toRows)
private def box17503_5_gram257_run0 : Option (Grid 11) := box17503_5_gram257_run0Rows.map Grid.ofRows
private theorem box17503_5_gram257_run0_eq : (box17503_5_gram256_left.bind (run row17503Orientation.signs 8 0x512021a9927697a1a2517251a98051a8908475a190a1a94190312150512051a850a89384918484a1a0818031)) = box17503_5_gram257_run0 := by decide +kernel

private def box17503_5_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram257_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a2517251a98051a8908475a190a1a94190312150))).map Grid.toRows)
private def box17503_5_gram257_run8 : Option (Grid 11) := box17503_5_gram257_run8Rows.map Grid.ofRows
private theorem box17503_5_gram257_run8_eq : (box17503_5_gram257_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a2517251a98051a8908475a190a1a94190312150)) = box17503_5_gram257_run8 := by decide +kernel

private def box17503_5_gram257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram257_run8.bind (run row17503Orientation.signs 6 0x512021a9927697a1a2517251))).map Grid.toRows)
private def box17503_5_gram257_run16 : Option (Grid 11) := box17503_5_gram257_run16Rows.map Grid.ofRows
private theorem box17503_5_gram257_run16_eq : (box17503_5_gram257_run8.bind (run row17503Orientation.signs 6 0x512021a9927697a1a2517251)) = box17503_5_gram257_run16 := by decide +kernel

private theorem box17503_5_gram257_run : box17503_5_gram256_left.bind (run row17503Orientation.signs 22 0x512021a9927697a1a2517251a98051a8908475a190a1a94190312150512051a850a89384918484a1a0818031) = box17503_5_gram257_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x512021a9927697a1a2517251a98051a8908475a190a1a94190312150512051a850a89384918484a1a0818031 box17503_5_gram257_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x512021a9927697a1a2517251a98051a8908475a190a1a94190312150 box17503_5_gram257_run8_eq (box17503_5_gram257_run16_eq))

def box17503_5_gram257 : Tree 11 := .close 22 0x512021a9927697a1a2517251a98051a8908475a190a1a94190312150512051a850a89384918484a1a0818031
private theorem box17503_5_gram257_checked : box17503_5_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram256_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram257_run (by decide +kernel)

private def box17503_5_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram256_right.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a25151a875a154a1938143812150512053a891a851a850a8a381a0818031))).map Grid.toRows)
private def box17503_5_gram258_run0 : Option (Grid 11) := box17503_5_gram258_run0Rows.map Grid.ofRows
private theorem box17503_5_gram258_run0_eq : (box17503_5_gram256_right.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a25151a875a154a1938143812150512053a891a851a850a8a381a0818031)) = box17503_5_gram258_run0 := by decide +kernel

private def box17503_5_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram258_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a25151a875a154a1938143812150))).map Grid.toRows)
private def box17503_5_gram258_run8 : Option (Grid 11) := box17503_5_gram258_run8Rows.map Grid.ofRows
private theorem box17503_5_gram258_run8_eq : (box17503_5_gram258_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a25151a875a154a1938143812150)) = box17503_5_gram258_run8 := by decide +kernel

private def box17503_5_gram258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram258_run8.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a1))).map Grid.toRows)
private def box17503_5_gram258_run16 : Option (Grid 11) := box17503_5_gram258_run16Rows.map Grid.ofRows
private theorem box17503_5_gram258_run16_eq : (box17503_5_gram258_run8.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a8a985954375a174a154a1)) = box17503_5_gram258_run16 := by decide +kernel

private def box17503_5_gram258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram258_run16.bind (run row17503Orientation.signs 5 0x927697a492a1a2517251))).map Grid.toRows)
private def box17503_5_gram258_run24 : Option (Grid 11) := box17503_5_gram258_run24Rows.map Grid.ofRows
private theorem box17503_5_gram258_run24_eq : (box17503_5_gram258_run16.bind (run row17503Orientation.signs 5 0x927697a492a1a2517251)) = box17503_5_gram258_run24 := by decide +kernel

private theorem box17503_5_gram258_run : box17503_5_gram256_right.bind (run row17503Orientation.signs 29 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a25151a875a154a1938143812150512053a891a851a850a8a381a0818031) = box17503_5_gram258_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a25151a875a154a1938143812150512053a891a851a850a8a381a0818031 box17503_5_gram258_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a25151a875a154a1938143812150 box17503_5_gram258_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x927697a492a1a2517251a94121a091a8a985954375a174a154a1 box17503_5_gram258_run16_eq (box17503_5_gram258_run24_eq)))

def box17503_5_gram258 : Tree 11 := .close 29 0x927697a492a1a2517251a94121a091a8a985954375a174a154a17451a25151a875a154a1938143812150512053a891a851a850a8a381a0818031
private theorem box17503_5_gram258_checked : box17503_5_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram256_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram258_run (by decide +kernel)

def box17503_5_gram256 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (184433201313025) box17503_5_gram257 box17503_5_gram258
private theorem box17503_5_gram256_checked : box17503_5_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram255_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram256_run box17503_5_gram256_left_eq box17503_5_gram256_right_eq box17503_5_gram257_checked box17503_5_gram258_checked

private def box17503_5_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram255_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_5_gram259_run0 : Option (Grid 11) := box17503_5_gram259_run0Rows.map Grid.ofRows
private theorem box17503_5_gram259_run0_eq : (box17503_5_gram255_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_5_gram259_run0 := by decide +kernel

private theorem box17503_5_gram259_run : box17503_5_gram255_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_5_gram259_run0 :=
  box17503_5_gram259_run0_eq

private def box17503_5_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram259_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram259_left : Option (Grid 11) := box17503_5_gram259_leftRows.map Grid.ofRows
private theorem box17503_5_gram259_left_eq : splitChild? row17503Orientation.signs box17503_5_gram259_run0 0 0 1 8 (184433201313025) false = box17503_5_gram259_left := by decide +kernel

private def box17503_5_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram259_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram259_right : Option (Grid 11) := box17503_5_gram259_rightRows.map Grid.ofRows
private theorem box17503_5_gram259_right_eq : splitChild? row17503Orientation.signs box17503_5_gram259_run0 0 0 1 8 (184433201313025) true = box17503_5_gram259_right := by decide +kernel

private def box17503_5_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram259_left.bind (run row17503Orientation.signs 8 0xa21021a99276a985a974954397a174a154a192a172a1a98174814381a25153a851a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram260_run0 : Option (Grid 11) := box17503_5_gram260_run0Rows.map Grid.ofRows
private theorem box17503_5_gram260_run0_eq : (box17503_5_gram259_left.bind (run row17503Orientation.signs 8 0xa21021a99276a985a974954397a174a154a192a172a1a98174814381a25153a851a89384918487a384a1a3814381a0818031)) = box17503_5_gram260_run0 := by decide +kernel

private def box17503_5_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram260_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a985a974954397a174a154a192a172a1a98174814381a25153a851a8))).map Grid.toRows)
private def box17503_5_gram260_run8 : Option (Grid 11) := box17503_5_gram260_run8Rows.map Grid.ofRows
private theorem box17503_5_gram260_run8_eq : (box17503_5_gram260_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a985a974954397a174a154a192a172a1a98174814381a25153a851a8)) = box17503_5_gram260_run8 := by decide +kernel

private def box17503_5_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram260_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a985a974954397a174a154a1))).map Grid.toRows)
private def box17503_5_gram260_run16 : Option (Grid 11) := box17503_5_gram260_run16Rows.map Grid.ofRows
private theorem box17503_5_gram260_run16_eq : (box17503_5_gram260_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a985a974954397a174a154a1)) = box17503_5_gram260_run16 := by decide +kernel

private def box17503_5_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram260_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_5_gram260_run24 : Option (Grid 11) := box17503_5_gram260_run24Rows.map Grid.ofRows
private theorem box17503_5_gram260_run24_eq : (box17503_5_gram260_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_5_gram260_run24 := by decide +kernel

private theorem box17503_5_gram260_run : box17503_5_gram259_left.bind (run row17503Orientation.signs 25 0xa21021a99276a985a974954397a174a154a192a172a1a98174814381a25153a851a89384918487a384a1a3814381a0818031) = box17503_5_gram260_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a99276a985a974954397a174a154a192a172a1a98174814381a25153a851a89384918487a384a1a3814381a0818031 box17503_5_gram260_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a985a974954397a174a154a192a172a1a98174814381a25153a851a8 box17503_5_gram260_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a985a974954397a174a154a1 box17503_5_gram260_run16_eq (box17503_5_gram260_run24_eq)))

def box17503_5_gram260 : Tree 11 := .close 25 0xa21021a99276a985a974954397a174a154a192a172a1a98174814381a25153a851a89384918487a384a1a3814381a0818031
private theorem box17503_5_gram260_checked : box17503_5_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram259_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram260_run (by decide +kernel)

private def box17503_5_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram259_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a9859785954375a154a1a2517251873175a851a871a4938487a174a1748143812150512053a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram261_run0 : Option (Grid 11) := box17503_5_gram261_run0Rows.map Grid.ofRows
private theorem box17503_5_gram261_run0_eq : (box17503_5_gram259_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a9859785954375a154a1a2517251873175a851a871a4938487a174a1748143812150512053a851a850a8918487a384a1a381a0818031)) = box17503_5_gram261_run0 := by decide +kernel

private def box17503_5_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram261_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a9859785954375a154a1a2517251873175a851a871a4938487a174a1748143812150512053a8))).map Grid.toRows)
private def box17503_5_gram261_run8 : Option (Grid 11) := box17503_5_gram261_run8Rows.map Grid.ofRows
private theorem box17503_5_gram261_run8_eq : (box17503_5_gram261_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a9859785954375a154a1a2517251873175a851a871a4938487a174a1748143812150512053a8)) = box17503_5_gram261_run8 := by decide +kernel

private def box17503_5_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram261_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a9859785954375a154a1a2517251873175a851a871a4))).map Grid.toRows)
private def box17503_5_gram261_run16 : Option (Grid 11) := box17503_5_gram261_run16Rows.map Grid.ofRows
private theorem box17503_5_gram261_run16_eq : (box17503_5_gram261_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a9859785954375a154a1a2517251873175a851a871a4)) = box17503_5_gram261_run16 := by decide +kernel

private def box17503_5_gram261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram261_run16.bind (run row17503Orientation.signs 7 0x8051512021a99276a98597859543))).map Grid.toRows)
private def box17503_5_gram261_run24 : Option (Grid 11) := box17503_5_gram261_run24Rows.map Grid.ofRows
private theorem box17503_5_gram261_run24_eq : (box17503_5_gram261_run16.bind (run row17503Orientation.signs 7 0x8051512021a99276a98597859543)) = box17503_5_gram261_run24 := by decide +kernel

private theorem box17503_5_gram261_run : box17503_5_gram259_right.bind (run row17503Orientation.signs 31 0x8051512021a99276a9859785954375a154a1a2517251873175a851a871a4938487a174a1748143812150512053a851a850a8918487a384a1a381a0818031) = box17503_5_gram261_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8051512021a99276a9859785954375a154a1a2517251873175a851a871a4938487a174a1748143812150512053a851a850a8918487a384a1a381a0818031 box17503_5_gram261_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8051512021a99276a9859785954375a154a1a2517251873175a851a871a4938487a174a1748143812150512053a8 box17503_5_gram261_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8051512021a99276a9859785954375a154a1a2517251873175a851a871a4 box17503_5_gram261_run16_eq (box17503_5_gram261_run24_eq)))

def box17503_5_gram261 : Tree 11 := .close 31 0x8051512021a99276a9859785954375a154a1a2517251873175a851a871a4938487a174a1748143812150512053a851a850a8918487a384a1a381a0818031
private theorem box17503_5_gram261_checked : box17503_5_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram259_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram261_run (by decide +kernel)

def box17503_5_gram259 : Tree 11 := .split 2 0xa083a381 1 8 (184433201313025) box17503_5_gram260 box17503_5_gram261
private theorem box17503_5_gram259_checked : box17503_5_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram255_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram259_run box17503_5_gram259_left_eq box17503_5_gram259_right_eq box17503_5_gram260_checked box17503_5_gram261_checked

def box17503_5_gram255 : Tree 11 := .split 0 0x0 8 10 (-107421595418692) box17503_5_gram256 box17503_5_gram259
private theorem box17503_5_gram255_checked : box17503_5_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram254_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram255_run box17503_5_gram255_left_eq box17503_5_gram255_right_eq box17503_5_gram256_checked box17503_5_gram259_checked

private def box17503_5_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram254_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_5_gram262_run0 : Option (Grid 11) := box17503_5_gram262_run0Rows.map Grid.ofRows
private theorem box17503_5_gram262_run0_eq : (box17503_5_gram254_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_5_gram262_run0 := by decide +kernel

private theorem box17503_5_gram262_run : box17503_5_gram254_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_5_gram262_run0 :=
  box17503_5_gram262_run0_eq

private def box17503_5_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram262_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram262_left : Option (Grid 11) := box17503_5_gram262_leftRows.map Grid.ofRows
private theorem box17503_5_gram262_left_eq : splitChild? row17503Orientation.signs box17503_5_gram262_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram262_left := by decide +kernel

private def box17503_5_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram262_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram262_right : Option (Grid 11) := box17503_5_gram262_rightRows.map Grid.ofRows
private theorem box17503_5_gram262_right_eq : splitChild? row17503Orientation.signs box17503_5_gram262_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram262_right := by decide +kernel

private def box17503_5_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram262_left.bind (run row17503Orientation.signs 8 0xa04140314381503153a851a8a28584a1))).map Grid.toRows)
private def box17503_5_gram263_run0 : Option (Grid 11) := box17503_5_gram263_run0Rows.map Grid.ofRows
private theorem box17503_5_gram263_run0_eq : (box17503_5_gram262_left.bind (run row17503Orientation.signs 8 0xa04140314381503153a851a8a28584a1)) = box17503_5_gram263_run0 := by decide +kernel

private theorem box17503_5_gram263_run : box17503_5_gram262_left.bind (run row17503Orientation.signs 8 0xa04140314381503153a851a8a28584a1) = box17503_5_gram263_run0 :=
  box17503_5_gram263_run0_eq

private def box17503_5_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram263_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram263_left : Option (Grid 11) := box17503_5_gram263_leftRows.map Grid.ofRows
private theorem box17503_5_gram263_left_eq : splitChild? row17503Orientation.signs box17503_5_gram263_run0 0 0 1 8 (184433201313025) false = box17503_5_gram263_left := by decide +kernel

private def box17503_5_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram263_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram263_right : Option (Grid 11) := box17503_5_gram263_rightRows.map Grid.ofRows
private theorem box17503_5_gram263_right_eq : splitChild? row17503Orientation.signs box17503_5_gram263_run0 0 0 1 8 (184433201313025) true = box17503_5_gram263_right := by decide +kernel

private def box17503_5_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram263_left.bind (run row17503Orientation.signs 8 0x729697a492a1a2517251a94121a091a8a985954375a174a154a1a25151a871a4938474a1748143812150512050a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram264_run0 : Option (Grid 11) := box17503_5_gram264_run0Rows.map Grid.ofRows
private theorem box17503_5_gram264_run0_eq : (box17503_5_gram263_left.bind (run row17503Orientation.signs 8 0x729697a492a1a2517251a94121a091a8a985954375a174a154a1a25151a871a4938474a1748143812150512050a8918487a384a1a381a0818031)) = box17503_5_gram264_run0 := by decide +kernel

private def box17503_5_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram264_run0.bind (run row17503Orientation.signs 8 0x729697a492a1a2517251a94121a091a8a985954375a174a154a1a25151a871a4938474a1748143812150))).map Grid.toRows)
private def box17503_5_gram264_run8 : Option (Grid 11) := box17503_5_gram264_run8Rows.map Grid.ofRows
private theorem box17503_5_gram264_run8_eq : (box17503_5_gram264_run0.bind (run row17503Orientation.signs 8 0x729697a492a1a2517251a94121a091a8a985954375a174a154a1a25151a871a4938474a1748143812150)) = box17503_5_gram264_run8 := by decide +kernel

private def box17503_5_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram264_run8.bind (run row17503Orientation.signs 8 0x729697a492a1a2517251a94121a091a8a985954375a174a154a1))).map Grid.toRows)
private def box17503_5_gram264_run16 : Option (Grid 11) := box17503_5_gram264_run16Rows.map Grid.ofRows
private theorem box17503_5_gram264_run16_eq : (box17503_5_gram264_run8.bind (run row17503Orientation.signs 8 0x729697a492a1a2517251a94121a091a8a985954375a174a154a1)) = box17503_5_gram264_run16 := by decide +kernel

private def box17503_5_gram264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram264_run16.bind (run row17503Orientation.signs 5 0x729697a492a1a2517251))).map Grid.toRows)
private def box17503_5_gram264_run24 : Option (Grid 11) := box17503_5_gram264_run24Rows.map Grid.ofRows
private theorem box17503_5_gram264_run24_eq : (box17503_5_gram264_run16.bind (run row17503Orientation.signs 5 0x729697a492a1a2517251)) = box17503_5_gram264_run24 := by decide +kernel

private theorem box17503_5_gram264_run : box17503_5_gram263_left.bind (run row17503Orientation.signs 29 0x729697a492a1a2517251a94121a091a8a985954375a174a154a1a25151a871a4938474a1748143812150512050a8918487a384a1a381a0818031) = box17503_5_gram264_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x729697a492a1a2517251a94121a091a8a985954375a174a154a1a25151a871a4938474a1748143812150512050a8918487a384a1a381a0818031 box17503_5_gram264_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x729697a492a1a2517251a94121a091a8a985954375a174a154a1a25151a871a4938474a1748143812150 box17503_5_gram264_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x729697a492a1a2517251a94121a091a8a985954375a174a154a1 box17503_5_gram264_run16_eq (box17503_5_gram264_run24_eq)))

def box17503_5_gram264 : Tree 11 := .close 29 0x729697a492a1a2517251a94121a091a8a985954375a174a154a1a25151a871a4938474a1748143812150512050a8918487a384a1a381a0818031
private theorem box17503_5_gram264_checked : box17503_5_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram263_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram264_run (by decide +kernel)

private def box17503_5_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram263_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1a251a041403121a095a851a851987453954375a154a193814381a941512053a891a851a850a884a1a381a08184318031))).map Grid.toRows)
private def box17503_5_gram265_run0 : Option (Grid 11) := box17503_5_gram265_run0Rows.map Grid.ofRows
private theorem box17503_5_gram265_run0_eq : (box17503_5_gram263_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1a251a041403121a095a851a851987453954375a154a193814381a941512053a891a851a850a884a1a381a08184318031)) = box17503_5_gram265_run0 := by decide +kernel

private def box17503_5_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram265_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1a251a041403121a095a851a851987453954375a154a193814381a941512053a8))).map Grid.toRows)
private def box17503_5_gram265_run8 : Option (Grid 11) := box17503_5_gram265_run8Rows.map Grid.ofRows
private theorem box17503_5_gram265_run8_eq : (box17503_5_gram265_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1a251a041403121a095a851a851987453954375a154a193814381a941512053a8)) = box17503_5_gram265_run8 := by decide +kernel

private def box17503_5_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram265_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1a251a041403121a095a851a851987453))).map Grid.toRows)
private def box17503_5_gram265_run16 : Option (Grid 11) := box17503_5_gram265_run16Rows.map Grid.ofRows
private theorem box17503_5_gram265_run16_eq : (box17503_5_gram265_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1a251a041403121a095a851a851987453)) = box17503_5_gram265_run16 := by decide +kernel

private def box17503_5_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram265_run16.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1))).map Grid.toRows)
private def box17503_5_gram265_run24 : Option (Grid 11) := box17503_5_gram265_run24Rows.map Grid.ofRows
private theorem box17503_5_gram265_run24_eq : (box17503_5_gram265_run16.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1)) = box17503_5_gram265_run24 := by decide +kernel

private def box17503_5_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram265_run24.bind (run row17503Orientation.signs 6 0xa21021a9927697a491a474a1))).map Grid.toRows)
private def box17503_5_gram265_run32 : Option (Grid 11) := box17503_5_gram265_run32Rows.map Grid.ofRows
private theorem box17503_5_gram265_run32_eq : (box17503_5_gram265_run24.bind (run row17503Orientation.signs 6 0xa21021a9927697a491a474a1)) = box17503_5_gram265_run32 := by decide +kernel

private theorem box17503_5_gram265_run : box17503_5_gram263_right.bind (run row17503Orientation.signs 38 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1a251a041403121a095a851a851987453954375a154a193814381a941512053a891a851a850a884a1a381a08184318031) = box17503_5_gram265_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1a251a041403121a095a851a851987453954375a154a193814381a941512053a891a851a850a884a1a381a08184318031 box17503_5_gram265_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1a251a041403121a095a851a851987453954375a154a193814381a941512053a8 box17503_5_gram265_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1a251a041403121a095a851a851987453 box17503_5_gram265_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1 box17503_5_gram265_run24_eq (box17503_5_gram265_run32_eq))))

def box17503_5_gram265 : Tree 11 := .close 38 0xa21021a9927697a491a474a1a2517251a94121a091a8a98571a475a1a251a041403121a095a851a851987453954375a154a193814381a941512053a891a851a850a884a1a381a08184318031
private theorem box17503_5_gram265_checked : box17503_5_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram263_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram265_run (by decide +kernel)

def box17503_5_gram263 : Tree 11 := .split 8 0xa04140314381503153a851a8a28584a1 1 8 (184433201313025) box17503_5_gram264 box17503_5_gram265
private theorem box17503_5_gram263_checked : box17503_5_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram262_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram263_run box17503_5_gram263_left_eq box17503_5_gram263_right_eq box17503_5_gram264_checked box17503_5_gram265_checked

private def box17503_5_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram262_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_5_gram266_run0 : Option (Grid 11) := box17503_5_gram266_run0Rows.map Grid.ofRows
private theorem box17503_5_gram266_run0_eq : (box17503_5_gram262_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_5_gram266_run0 := by decide +kernel

private theorem box17503_5_gram266_run : box17503_5_gram262_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_5_gram266_run0 :=
  box17503_5_gram266_run0_eq

private def box17503_5_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram266_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram266_left : Option (Grid 11) := box17503_5_gram266_leftRows.map Grid.ofRows
private theorem box17503_5_gram266_left_eq : splitChild? row17503Orientation.signs box17503_5_gram266_run0 0 0 1 8 (184433201313025) false = box17503_5_gram266_left := by decide +kernel

private def box17503_5_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram266_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram266_right : Option (Grid 11) := box17503_5_gram266_rightRows.map Grid.ofRows
private theorem box17503_5_gram266_right_eq : splitChild? row17503Orientation.signs box17503_5_gram266_run0 0 0 1 8 (184433201313025) true = box17503_5_gram266_right := by decide +kernel

private def box17503_5_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram266_left.bind (run row17503Orientation.signs 8 0x9276928597a17251a94182a021a091a8a985954375a154a193814381a25153a851a8918484a1a0818031))).map Grid.toRows)
private def box17503_5_gram267_run0 : Option (Grid 11) := box17503_5_gram267_run0Rows.map Grid.ofRows
private theorem box17503_5_gram267_run0_eq : (box17503_5_gram266_left.bind (run row17503Orientation.signs 8 0x9276928597a17251a94182a021a091a8a985954375a154a193814381a25153a851a8918484a1a0818031)) = box17503_5_gram267_run0 := by decide +kernel

private def box17503_5_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram267_run0.bind (run row17503Orientation.signs 8 0x9276928597a17251a94182a021a091a8a985954375a154a19381))).map Grid.toRows)
private def box17503_5_gram267_run8 : Option (Grid 11) := box17503_5_gram267_run8Rows.map Grid.ofRows
private theorem box17503_5_gram267_run8_eq : (box17503_5_gram267_run0.bind (run row17503Orientation.signs 8 0x9276928597a17251a94182a021a091a8a985954375a154a19381)) = box17503_5_gram267_run8 := by decide +kernel

private def box17503_5_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram267_run8.bind (run row17503Orientation.signs 5 0x9276928597a17251a941))).map Grid.toRows)
private def box17503_5_gram267_run16 : Option (Grid 11) := box17503_5_gram267_run16Rows.map Grid.ofRows
private theorem box17503_5_gram267_run16_eq : (box17503_5_gram267_run8.bind (run row17503Orientation.signs 5 0x9276928597a17251a941)) = box17503_5_gram267_run16 := by decide +kernel

private theorem box17503_5_gram267_run : box17503_5_gram266_left.bind (run row17503Orientation.signs 21 0x9276928597a17251a94182a021a091a8a985954375a154a193814381a25153a851a8918484a1a0818031) = box17503_5_gram267_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9276928597a17251a94182a021a091a8a985954375a154a193814381a25153a851a8918484a1a0818031 box17503_5_gram267_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9276928597a17251a94182a021a091a8a985954375a154a19381 box17503_5_gram267_run8_eq (box17503_5_gram267_run16_eq))

def box17503_5_gram267 : Tree 11 := .close 21 0x9276928597a17251a94182a021a091a8a985954375a154a193814381a25153a851a8918484a1a0818031
private theorem box17503_5_gram267_checked : box17503_5_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram266_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram267_run (by decide +kernel)

private def box17503_5_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram266_right.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a94121a091a887a5a98571a4954375a174a154a17451a25151a854a12150512053a851a850a8938484a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram268_run0 : Option (Grid 11) := box17503_5_gram268_run0Rows.map Grid.ofRows
private theorem box17503_5_gram268_run0_eq : (box17503_5_gram266_right.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a94121a091a887a5a98571a4954375a174a154a17451a25151a854a12150512053a851a850a8938484a1a3814381a0818031)) = box17503_5_gram268_run0 := by decide +kernel

private def box17503_5_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram268_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a94121a091a887a5a98571a4954375a174a154a17451a25151a854a12150512053a8))).map Grid.toRows)
private def box17503_5_gram268_run8 : Option (Grid 11) := box17503_5_gram268_run8Rows.map Grid.ofRows
private theorem box17503_5_gram268_run8_eq : (box17503_5_gram268_run0.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a94121a091a887a5a98571a4954375a174a154a17451a25151a854a12150512053a8)) = box17503_5_gram268_run8 := by decide +kernel

private def box17503_5_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram268_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a94121a091a887a5a98571a4954375a174a1))).map Grid.toRows)
private def box17503_5_gram268_run16 : Option (Grid 11) := box17503_5_gram268_run16Rows.map Grid.ofRows
private theorem box17503_5_gram268_run16_eq : (box17503_5_gram268_run8.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a94121a091a887a5a98571a4954375a174a1)) = box17503_5_gram268_run16 := by decide +kernel

private def box17503_5_gram268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram268_run16.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a941))).map Grid.toRows)
private def box17503_5_gram268_run24 : Option (Grid 11) := box17503_5_gram268_run24Rows.map Grid.ofRows
private theorem box17503_5_gram268_run24_eq : (box17503_5_gram268_run16.bind (run row17503Orientation.signs 8 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a941)) = box17503_5_gram268_run24 := by decide +kernel

private def box17503_5_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram268_run24.bind (run row17503Orientation.signs 7 0x429882a742a77296927682a597a4))).map Grid.toRows)
private def box17503_5_gram268_run32 : Option (Grid 11) := box17503_5_gram268_run32Rows.map Grid.ofRows
private theorem box17503_5_gram268_run32_eq : (box17503_5_gram268_run24.bind (run row17503Orientation.signs 7 0x429882a742a77296927682a597a4)) = box17503_5_gram268_run32 := by decide +kernel

private theorem box17503_5_gram268_run : box17503_5_gram266_right.bind (run row17503Orientation.signs 39 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a94121a091a887a5a98571a4954375a174a154a17451a25151a854a12150512053a851a850a8938484a1a3814381a0818031) = box17503_5_gram268_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a94121a091a887a5a98571a4954375a174a154a17451a25151a854a12150512053a851a850a8938484a1a3814381a0818031 box17503_5_gram268_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a94121a091a887a5a98571a4954375a174a154a17451a25151a854a12150512053a8 box17503_5_gram268_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a94121a091a887a5a98571a4954375a174a1 box17503_5_gram268_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a941 box17503_5_gram268_run24_eq (box17503_5_gram268_run32_eq))))

def box17503_5_gram268 : Tree 11 := .close 39 0x429882a742a77296927682a597a487a174a192a142a1a25172514251a94121a091a887a5a98571a4954375a174a154a17451a25151a854a12150512053a851a850a8938484a1a3814381a0818031
private theorem box17503_5_gram268_checked : box17503_5_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram266_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram268_run (by decide +kernel)

def box17503_5_gram266 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (184433201313025) box17503_5_gram267 box17503_5_gram268
private theorem box17503_5_gram266_checked : box17503_5_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram262_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram266_run box17503_5_gram266_left_eq box17503_5_gram266_right_eq box17503_5_gram267_checked box17503_5_gram268_checked

def box17503_5_gram262 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-107421595418692) box17503_5_gram263 box17503_5_gram266
private theorem box17503_5_gram262_checked : box17503_5_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram254_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram262_run box17503_5_gram262_left_eq box17503_5_gram262_right_eq box17503_5_gram263_checked box17503_5_gram266_checked

def box17503_5_gram254 : Tree 11 := .split 1 0x8431 1 10 (81885787159368) box17503_5_gram255 box17503_5_gram262
private theorem box17503_5_gram254_checked : box17503_5_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram248_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram254_run box17503_5_gram254_left_eq box17503_5_gram254_right_eq box17503_5_gram255_checked box17503_5_gram262_checked

def box17503_5_gram248 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram249 box17503_5_gram254
theorem box17503_5_gram248_checked : box17503_5_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram220_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram248_run box17503_5_gram248_left_eq box17503_5_gram248_right_eq box17503_5_gram249_checked box17503_5_gram254_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

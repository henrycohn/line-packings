module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1051_left.bind (run row17503Orientation.signs 8 0x605260818671657181a961a975a8519891a46194508495a354a3718387a184a154a140a1a891a39143919381a081a941a031803164a981a953a8a38591a4a194a3919381a94191a881a591a4a981))).map Grid.toRows)
private def box17503_11_gram1052_run0 : Option (Grid 11) := box17503_11_gram1052_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1052_run0_eq : (box17503_11_gram1051_left.bind (run row17503Orientation.signs 8 0x605260818671657181a961a975a8519891a46194508495a354a3718387a184a154a140a1a891a39143919381a081a941a031803164a981a953a8a38591a4a194a3919381a94191a881a591a4a981)) = box17503_11_gram1052_run0 := by decide +kernel

private def box17503_11_gram1052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1052_run0.bind (run row17503Orientation.signs 8 0x605260818671657181a961a975a8519891a46194508495a354a3718387a184a154a140a1a891a39143919381a081a941a031803164a981a953a8a38591a4))).map Grid.toRows)
private def box17503_11_gram1052_run8 : Option (Grid 11) := box17503_11_gram1052_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1052_run8_eq : (box17503_11_gram1052_run0.bind (run row17503Orientation.signs 8 0x605260818671657181a961a975a8519891a46194508495a354a3718387a184a154a140a1a891a39143919381a081a941a031803164a981a953a8a38591a4)) = box17503_11_gram1052_run8 := by decide +kernel

private def box17503_11_gram1052_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1052_run8.bind (run row17503Orientation.signs 8 0x605260818671657181a961a975a8519891a46194508495a354a3718387a184a154a140a1a891a39143919381a081))).map Grid.toRows)
private def box17503_11_gram1052_run16 : Option (Grid 11) := box17503_11_gram1052_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1052_run16_eq : (box17503_11_gram1052_run8.bind (run row17503Orientation.signs 8 0x605260818671657181a961a975a8519891a46194508495a354a3718387a184a154a140a1a891a39143919381a081)) = box17503_11_gram1052_run16 := by decide +kernel

private def box17503_11_gram1052_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1052_run16.bind (run row17503Orientation.signs 8 0x605260818671657181a961a975a8519891a46194508495a354a3718387a1))).map Grid.toRows)
private def box17503_11_gram1052_run24 : Option (Grid 11) := box17503_11_gram1052_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1052_run24_eq : (box17503_11_gram1052_run16.bind (run row17503Orientation.signs 8 0x605260818671657181a961a975a8519891a46194508495a354a3718387a1)) = box17503_11_gram1052_run24 := by decide +kernel

private def box17503_11_gram1052_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1052_run24.bind (run row17503Orientation.signs 7 0x605260818671657181a961a975a8))).map Grid.toRows)
private def box17503_11_gram1052_run32 : Option (Grid 11) := box17503_11_gram1052_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1052_run32_eq : (box17503_11_gram1052_run24.bind (run row17503Orientation.signs 7 0x605260818671657181a961a975a8)) = box17503_11_gram1052_run32 := by decide +kernel

private theorem box17503_11_gram1052_run : box17503_11_gram1051_left.bind (run row17503Orientation.signs 39 0x605260818671657181a961a975a8519891a46194508495a354a3718387a184a154a140a1a891a39143919381a081a941a031803164a981a953a8a38591a4a194a3919381a94191a881a591a4a981) = box17503_11_gram1052_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x605260818671657181a961a975a8519891a46194508495a354a3718387a184a154a140a1a891a39143919381a081a941a031803164a981a953a8a38591a4a194a3919381a94191a881a591a4a981 box17503_11_gram1052_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x605260818671657181a961a975a8519891a46194508495a354a3718387a184a154a140a1a891a39143919381a081a941a031803164a981a953a8a38591a4 box17503_11_gram1052_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x605260818671657181a961a975a8519891a46194508495a354a3718387a184a154a140a1a891a39143919381a081 box17503_11_gram1052_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x605260818671657181a961a975a8519891a46194508495a354a3718387a1 box17503_11_gram1052_run24_eq (box17503_11_gram1052_run32_eq))))

def box17503_11_gram1052 : Tree 11 := .close 39 0x605260818671657181a961a975a8519891a46194508495a354a3718387a184a154a140a1a891a39143919381a081a941a031803164a981a953a8a38591a4a194a3919381a94191a881a591a4a981
theorem box17503_11_gram1052_checked : box17503_11_gram1052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1051_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1052_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order11StressFaces

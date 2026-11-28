module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1109_left.bind (run row17503Orientation.signs 8 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381a081a941a031803164a981a953a8a385a28591a4a194a891a3919381a94181a953a891a882a5a385a28591a487a1a981))).map Grid.toRows)
private def box17503_12_gram1110_run0 : Option (Grid 11) := box17503_12_gram1110_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1110_run0_eq : (box17503_12_gram1109_left.bind (run row17503Orientation.signs 8 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381a081a941a031803164a981a953a8a385a28591a4a194a891a3919381a94181a953a891a882a5a385a28591a487a1a981)) = box17503_12_gram1110_run0 := by decide +kernel

private def box17503_12_gram1110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1110_run0.bind (run row17503Orientation.signs 8 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381a081a941a031803164a981a953a8a385a28591a4a194a891a3919381a94181a9))).map Grid.toRows)
private def box17503_12_gram1110_run8 : Option (Grid 11) := box17503_12_gram1110_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1110_run8_eq : (box17503_12_gram1110_run0.bind (run row17503Orientation.signs 8 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381a081a941a031803164a981a953a8a385a28591a4a194a891a3919381a94181a9)) = box17503_12_gram1110_run8 := by decide +kernel

private def box17503_12_gram1110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1110_run8.bind (run row17503Orientation.signs 8 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381a081a941a031803164a981a953a8a385))).map Grid.toRows)
private def box17503_12_gram1110_run16 : Option (Grid 11) := box17503_12_gram1110_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1110_run16_eq : (box17503_12_gram1110_run8.bind (run row17503Orientation.signs 8 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381a081a941a031803164a981a953a8a385)) = box17503_12_gram1110_run16 := by decide +kernel

private def box17503_12_gram1110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1110_run16.bind (run row17503Orientation.signs 8 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381))).map Grid.toRows)
private def box17503_12_gram1110_run24 : Option (Grid 11) := box17503_12_gram1110_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1110_run24_eq : (box17503_12_gram1110_run16.bind (run row17503Orientation.signs 8 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381)) = box17503_12_gram1110_run24 := by decide +kernel

private def box17503_12_gram1110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1110_run24.bind (run row17503Orientation.signs 8 0x726172512180824042a981a961a975a85198429682a56194))).map Grid.toRows)
private def box17503_12_gram1110_run32 : Option (Grid 11) := box17503_12_gram1110_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1110_run32_eq : (box17503_12_gram1110_run24.bind (run row17503Orientation.signs 8 0x726172512180824042a981a961a975a85198429682a56194)) = box17503_12_gram1110_run32 := by decide +kernel

private def box17503_12_gram1110_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1110_run32.bind (run row17503Orientation.signs 4 0x7261725121808240))).map Grid.toRows)
private def box17503_12_gram1110_run40 : Option (Grid 11) := box17503_12_gram1110_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1110_run40_eq : (box17503_12_gram1110_run32.bind (run row17503Orientation.signs 4 0x7261725121808240)) = box17503_12_gram1110_run40 := by decide +kernel

private theorem box17503_12_gram1110_run : box17503_12_gram1109_left.bind (run row17503Orientation.signs 44 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381a081a941a031803164a981a953a8a385a28591a4a194a891a3919381a94181a953a891a882a5a385a28591a487a1a981) = box17503_12_gram1110_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381a081a941a031803164a981a953a8a385a28591a4a194a891a3919381a94181a953a891a882a5a385a28591a487a1a981 box17503_12_gram1110_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381a081a941a031803164a981a953a8a385a28591a4a194a891a3919381a94181a9 box17503_12_gram1110_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381a081a941a031803164a981a953a8a385 box17503_12_gram1110_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381 box17503_12_gram1110_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x726172512180824042a981a961a975a85198429682a56194 box17503_12_gram1110_run32_eq (box17503_12_gram1110_run40_eq)))))

def box17503_12_gram1110 : Tree 11 := .close 44 0x726172512180824042a981a961a975a85198429682a5619495a392a3718384a140a1a891a3919381a081a941a031803164a981a953a8a385a28591a4a194a891a3919381a94181a953a891a882a5a385a28591a487a1a981
theorem box17503_12_gram1110_checked : box17503_12_gram1110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1109_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1110_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order11StressFaces

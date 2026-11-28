module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1212_left.bind (run row17503Orientation.signs 8 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194718384a18491403164a981a961a995a843919381a9419031803181a9a19495a397a1a3919381a94175a853a891a887a1))).map Grid.toRows)
private def box17503_14_gram1213_run0 : Option (Grid 11) := box17503_14_gram1213_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1213_run0_eq : (box17503_14_gram1212_left.bind (run row17503Orientation.signs 8 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194718384a18491403164a981a961a995a843919381a9419031803181a9a19495a397a1a3919381a94175a853a891a887a1)) = box17503_14_gram1213_run0 := by decide +kernel

private def box17503_14_gram1213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1213_run0.bind (run row17503Orientation.signs 8 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194718384a18491403164a981a961a995a843919381a9419031803181a9a19495a3))).map Grid.toRows)
private def box17503_14_gram1213_run8 : Option (Grid 11) := box17503_14_gram1213_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1213_run8_eq : (box17503_14_gram1213_run0.bind (run row17503Orientation.signs 8 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194718384a18491403164a981a961a995a843919381a9419031803181a9a19495a3)) = box17503_14_gram1213_run8 := by decide +kernel

private def box17503_14_gram1213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1213_run8.bind (run row17503Orientation.signs 8 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194718384a18491403164a981a961a995a8))).map Grid.toRows)
private def box17503_14_gram1213_run16 : Option (Grid 11) := box17503_14_gram1213_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1213_run16_eq : (box17503_14_gram1213_run8.bind (run row17503Orientation.signs 8 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194718384a18491403164a981a961a995a8)) = box17503_14_gram1213_run16 := by decide +kernel

private def box17503_14_gram1213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1213_run16.bind (run row17503Orientation.signs 8 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194))).map Grid.toRows)
private def box17503_14_gram1213_run24 : Option (Grid 11) := box17503_14_gram1213_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1213_run24_eq : (box17503_14_gram1213_run16.bind (run row17503Orientation.signs 8 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194)) = box17503_14_gram1213_run24 := by decide +kernel

private def box17503_14_gram1213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1213_run24.bind (run row17503Orientation.signs 8 0x61946084648060528671657161946480605286716571619464806052657161946480))).map Grid.toRows)
private def box17503_14_gram1213_run32 : Option (Grid 11) := box17503_14_gram1213_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1213_run32_eq : (box17503_14_gram1213_run24.bind (run row17503Orientation.signs 8 0x61946084648060528671657161946480605286716571619464806052657161946480)) = box17503_14_gram1213_run32 := by decide +kernel

private def box17503_14_gram1213_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1213_run32.bind (run row17503Orientation.signs 8 0x619460846480605286716571619464806052))).map Grid.toRows)
private def box17503_14_gram1213_run40 : Option (Grid 11) := box17503_14_gram1213_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1213_run40_eq : (box17503_14_gram1213_run32.bind (run row17503Orientation.signs 8 0x619460846480605286716571619464806052)) = box17503_14_gram1213_run40 := by decide +kernel

private def box17503_14_gram1213_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1213_run40.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_14_gram1213_run48 : Option (Grid 11) := box17503_14_gram1213_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1213_run48_eq : (box17503_14_gram1213_run40.bind (run row17503Orientation.signs 1 0x6194)) = box17503_14_gram1213_run48 := by decide +kernel

private theorem box17503_14_gram1213_run : box17503_14_gram1212_left.bind (run row17503Orientation.signs 49 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194718384a18491403164a981a961a995a843919381a9419031803181a9a19495a397a1a3919381a94175a853a891a887a1) = box17503_14_gram1213_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194718384a18491403164a981a961a995a843919381a9419031803181a9a19495a397a1a3919381a94175a853a891a887a1 box17503_14_gram1213_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194718384a18491403164a981a961a995a843919381a9419031803181a9a19495a3 box17503_14_gram1213_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194718384a18491403164a981a961a995a8 box17503_14_gram1213_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194 box17503_14_gram1213_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x61946084648060528671657161946480605286716571619464806052657161946480 box17503_14_gram1213_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x619460846480605286716571619464806052 box17503_14_gram1213_run40_eq (box17503_14_gram1213_run48_eq))))))

private def box17503_14_gram1213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1213_run48 0 0 1 8 (167310161344753) false).map Grid.toRows)
private def box17503_14_gram1213_left : Option (Grid 11) := box17503_14_gram1213_leftRows.map Grid.ofRows
private theorem box17503_14_gram1213_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1213_run48 0 0 1 8 (167310161344753) false = box17503_14_gram1213_left := by decide +kernel

private def box17503_14_gram1213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1213_run48 0 0 1 8 (167310161344753) true).map Grid.toRows)
private def box17503_14_gram1213_right : Option (Grid 11) := box17503_14_gram1213_rightRows.map Grid.ofRows
private theorem box17503_14_gram1213_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1213_run48 0 0 1 8 (167310161344753) true = box17503_14_gram1213_right := by decide +kernel

private def box17503_14_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1213_left.bind (run row17503Orientation.signs 8 0x9062605260816571927172618690618061502150652090a850a85198a098a085508454a371835062605284a140a18491a3814381a08190816081867165718031))).map Grid.toRows)
private def box17503_14_gram1214_run0 : Option (Grid 11) := box17503_14_gram1214_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1214_run0_eq : (box17503_14_gram1213_left.bind (run row17503Orientation.signs 8 0x9062605260816571927172618690618061502150652090a850a85198a098a085508454a371835062605284a140a18491a3814381a08190816081867165718031)) = box17503_14_gram1214_run0 := by decide +kernel

private def box17503_14_gram1214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1214_run0.bind (run row17503Orientation.signs 8 0x9062605260816571927172618690618061502150652090a850a85198a098a085508454a371835062605284a140a18491))).map Grid.toRows)
private def box17503_14_gram1214_run8 : Option (Grid 11) := box17503_14_gram1214_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1214_run8_eq : (box17503_14_gram1214_run0.bind (run row17503Orientation.signs 8 0x9062605260816571927172618690618061502150652090a850a85198a098a085508454a371835062605284a140a18491)) = box17503_14_gram1214_run8 := by decide +kernel

private def box17503_14_gram1214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1214_run8.bind (run row17503Orientation.signs 8 0x9062605260816571927172618690618061502150652090a850a85198a098a085))).map Grid.toRows)
private def box17503_14_gram1214_run16 : Option (Grid 11) := box17503_14_gram1214_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1214_run16_eq : (box17503_14_gram1214_run8.bind (run row17503Orientation.signs 8 0x9062605260816571927172618690618061502150652090a850a85198a098a085)) = box17503_14_gram1214_run16 := by decide +kernel

private def box17503_14_gram1214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1214_run16.bind (run row17503Orientation.signs 8 0x90626052608165719271726186906180))).map Grid.toRows)
private def box17503_14_gram1214_run24 : Option (Grid 11) := box17503_14_gram1214_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1214_run24_eq : (box17503_14_gram1214_run16.bind (run row17503Orientation.signs 8 0x90626052608165719271726186906180)) = box17503_14_gram1214_run24 := by decide +kernel

private theorem box17503_14_gram1214_run : box17503_14_gram1213_left.bind (run row17503Orientation.signs 32 0x9062605260816571927172618690618061502150652090a850a85198a098a085508454a371835062605284a140a18491a3814381a08190816081867165718031) = box17503_14_gram1214_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9062605260816571927172618690618061502150652090a850a85198a098a085508454a371835062605284a140a18491a3814381a08190816081867165718031 box17503_14_gram1214_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9062605260816571927172618690618061502150652090a850a85198a098a085508454a371835062605284a140a18491 box17503_14_gram1214_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9062605260816571927172618690618061502150652090a850a85198a098a085 box17503_14_gram1214_run16_eq (box17503_14_gram1214_run24_eq)))

def box17503_14_gram1214 : Tree 11 := .close 32 0x9062605260816571927172618690618061502150652090a850a85198a098a085508454a371835062605284a140a18491a3814381a08190816081867165718031
private theorem box17503_14_gram1214_checked : box17503_14_gram1214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1213_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1214_run (by decide +kernel)

private def box17503_14_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1213_right.bind (run row17503Orientation.signs 1 0xa981))).map Grid.toRows)
private def box17503_14_gram1215_run0 : Option (Grid 11) := box17503_14_gram1215_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1215_run0_eq : (box17503_14_gram1213_right.bind (run row17503Orientation.signs 1 0xa981)) = box17503_14_gram1215_run0 := by decide +kernel

private theorem box17503_14_gram1215_run : box17503_14_gram1213_right.bind (run row17503Orientation.signs 1 0xa981) = box17503_14_gram1215_run0 :=
  box17503_14_gram1215_run0_eq

def box17503_14_gram1215 : Tree 11 := .close 1 0xa981
private theorem box17503_14_gram1215_checked : box17503_14_gram1215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1213_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1215_run (by decide +kernel)

def box17503_14_gram1213 : Tree 11 := .split 49 0x61946084648060528671657161946480605286716571619464806052657161946480605254a18671657153a8519850986194718384a18491403164a981a961a995a843919381a9419031803181a9a19495a397a1a3919381a94175a853a891a887a1 1 8 (167310161344753) box17503_14_gram1214 box17503_14_gram1215
theorem box17503_14_gram1213_checked : box17503_14_gram1213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1212_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1213_run box17503_14_gram1213_left_eq box17503_14_gram1213_right_eq box17503_14_gram1214_checked box17503_14_gram1215_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

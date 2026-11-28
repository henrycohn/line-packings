module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram935_run : box17503_4_gram934_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram934_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram934_left

private def box17503_4_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram934_left 0 0 8 10 (-68207780939867) false).map Grid.toRows)
private def box17503_4_gram935_left : Option (Grid 11) := box17503_4_gram935_leftRows.map Grid.ofRows
private theorem box17503_4_gram935_left_eq : splitChild? row17503Orientation.signs box17503_4_gram934_left 0 0 8 10 (-68207780939867) false = box17503_4_gram935_left := by decide +kernel

private def box17503_4_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram934_left 0 0 8 10 (-68207780939867) true).map Grid.toRows)
private def box17503_4_gram935_right : Option (Grid 11) := box17503_4_gram935_rightRows.map Grid.ofRows
private theorem box17503_4_gram935_right_eq : splitChild? row17503Orientation.signs box17503_4_gram934_left 0 0 8 10 (-68207780939867) true = box17503_4_gram935_right := by decide +kernel

private theorem box17503_4_gram936_run : box17503_4_gram935_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram935_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram935_left

private def box17503_4_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram935_left 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram936_left : Option (Grid 11) := box17503_4_gram936_leftRows.map Grid.ofRows
private theorem box17503_4_gram936_left_eq : splitChild? row17503Orientation.signs box17503_4_gram935_left 0 0 1 8 (121934801418028) false = box17503_4_gram936_left := by decide +kernel

private def box17503_4_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram935_left 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram936_right : Option (Grid 11) := box17503_4_gram936_rightRows.map Grid.ofRows
private theorem box17503_4_gram936_right_eq : splitChild? row17503Orientation.signs box17503_4_gram935_left 0 0 1 8 (121934801418028) true = box17503_4_gram936_right := by decide +kernel

private def box17503_4_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram936_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_4_gram937_run0 : Option (Grid 11) := box17503_4_gram937_run0Rows.map Grid.ofRows
private theorem box17503_4_gram937_run0_eq : (box17503_4_gram936_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_4_gram937_run0 := by decide +kernel

private theorem box17503_4_gram937_run : box17503_4_gram936_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_4_gram937_run0 :=
  box17503_4_gram937_run0_eq

private def box17503_4_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram937_run0 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram937_left : Option (Grid 11) := box17503_4_gram937_leftRows.map Grid.ofRows
private theorem box17503_4_gram937_left_eq : splitChild? row17503Orientation.signs box17503_4_gram937_run0 0 0 1 10 (157919275764189) false = box17503_4_gram937_left := by decide +kernel

private def box17503_4_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram937_run0 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram937_right : Option (Grid 11) := box17503_4_gram937_rightRows.map Grid.ofRows
private theorem box17503_4_gram937_right_eq : splitChild? row17503Orientation.signs box17503_4_gram937_run0 0 0 1 10 (157919275764189) true = box17503_4_gram937_right := by decide +kernel

private def box17503_4_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram937_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081))).map Grid.toRows)
private def box17503_4_gram938_run0 : Option (Grid 11) := box17503_4_gram938_run0Rows.map Grid.ofRows
private theorem box17503_4_gram938_run0_eq : (box17503_4_gram937_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081)) = box17503_4_gram938_run0 := by decide +kernel

private theorem box17503_4_gram938_run : box17503_4_gram937_left.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a081) = box17503_4_gram938_run0 :=
  box17503_4_gram938_run0_eq

private def box17503_4_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram938_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram938_left : Option (Grid 11) := box17503_4_gram938_leftRows.map Grid.ofRows
private theorem box17503_4_gram938_left_eq : splitChild? row17503Orientation.signs box17503_4_gram938_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram938_left := by decide +kernel

private def box17503_4_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram938_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram938_right : Option (Grid 11) := box17503_4_gram938_rightRows.map Grid.ofRows
private theorem box17503_4_gram938_right_eq : splitChild? row17503Orientation.signs box17503_4_gram938_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram938_right := by decide +kernel

private def box17503_4_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram938_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a2859184a98184a082a04081a2519580215051a850a882a59184908484a0))).map Grid.toRows)
private def box17503_4_gram939_run0 : Option (Grid 11) := box17503_4_gram939_run0Rows.map Grid.ofRows
private theorem box17503_4_gram939_run0_eq : (box17503_4_gram938_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a2859184a98184a082a04081a2519580215051a850a882a59184908484a0)) = box17503_4_gram939_run0 := by decide +kernel

private def box17503_4_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram939_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a2859184a98184a082a04081a251))).map Grid.toRows)
private def box17503_4_gram939_run8 : Option (Grid 11) := box17503_4_gram939_run8Rows.map Grid.ofRows
private theorem box17503_4_gram939_run8_eq : (box17503_4_gram939_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a2859184a98184a082a04081a251)) = box17503_4_gram939_run8 := by decide +kernel

private def box17503_4_gram939_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram939_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_4_gram939_run16 : Option (Grid 11) := box17503_4_gram939_run16Rows.map Grid.ofRows
private theorem box17503_4_gram939_run16_eq : (box17503_4_gram939_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_4_gram939_run16 := by decide +kernel

private theorem box17503_4_gram939_run : box17503_4_gram938_left.bind (run row17503Orientation.signs 20 0x809490a2905292a121a0a2859184a98184a082a04081a2519580215051a850a882a59184908484a0) = box17503_4_gram939_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a121a0a2859184a98184a082a04081a2519580215051a850a882a59184908484a0 box17503_4_gram939_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a121a0a2859184a98184a082a04081a251 box17503_4_gram939_run8_eq (box17503_4_gram939_run16_eq))

def box17503_4_gram939 : Tree 11 := .close 20 0x809490a2905292a121a0a2859184a98184a082a04081a2519580215051a850a882a59184908484a0
private theorem box17503_4_gram939_checked : box17503_4_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram938_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram939_run (by decide +kernel)

private def box17503_4_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram938_right.bind (run row17503Orientation.signs 8 0x409880a5809450929582905292a1a981908182a021a0a28591849084954354a193814381408184a082a0a25053a851a850a840a1a381a081))).map Grid.toRows)
private def box17503_4_gram940_run0 : Option (Grid 11) := box17503_4_gram940_run0Rows.map Grid.ofRows
private theorem box17503_4_gram940_run0_eq : (box17503_4_gram938_right.bind (run row17503Orientation.signs 8 0x409880a5809450929582905292a1a981908182a021a0a28591849084954354a193814381408184a082a0a25053a851a850a840a1a381a081)) = box17503_4_gram940_run0 := by decide +kernel

private def box17503_4_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram940_run0.bind (run row17503Orientation.signs 8 0x409880a5809450929582905292a1a981908182a021a0a28591849084954354a193814381408184a0))).map Grid.toRows)
private def box17503_4_gram940_run8 : Option (Grid 11) := box17503_4_gram940_run8Rows.map Grid.ofRows
private theorem box17503_4_gram940_run8_eq : (box17503_4_gram940_run0.bind (run row17503Orientation.signs 8 0x409880a5809450929582905292a1a981908182a021a0a28591849084954354a193814381408184a0)) = box17503_4_gram940_run8 := by decide +kernel

private def box17503_4_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram940_run8.bind (run row17503Orientation.signs 8 0x409880a5809450929582905292a1a981908182a021a0a285))).map Grid.toRows)
private def box17503_4_gram940_run16 : Option (Grid 11) := box17503_4_gram940_run16Rows.map Grid.ofRows
private theorem box17503_4_gram940_run16_eq : (box17503_4_gram940_run8.bind (run row17503Orientation.signs 8 0x409880a5809450929582905292a1a981908182a021a0a285)) = box17503_4_gram940_run16 := by decide +kernel

private def box17503_4_gram940_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram940_run16.bind (run row17503Orientation.signs 4 0x409880a580945092))).map Grid.toRows)
private def box17503_4_gram940_run24 : Option (Grid 11) := box17503_4_gram940_run24Rows.map Grid.ofRows
private theorem box17503_4_gram940_run24_eq : (box17503_4_gram940_run16.bind (run row17503Orientation.signs 4 0x409880a580945092)) = box17503_4_gram940_run24 := by decide +kernel

private theorem box17503_4_gram940_run : box17503_4_gram938_right.bind (run row17503Orientation.signs 28 0x409880a5809450929582905292a1a981908182a021a0a28591849084954354a193814381408184a082a0a25053a851a850a840a1a381a081) = box17503_4_gram940_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x409880a5809450929582905292a1a981908182a021a0a28591849084954354a193814381408184a082a0a25053a851a850a840a1a381a081 box17503_4_gram940_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x409880a5809450929582905292a1a981908182a021a0a28591849084954354a193814381408184a0 box17503_4_gram940_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x409880a5809450929582905292a1a981908182a021a0a285 box17503_4_gram940_run16_eq (box17503_4_gram940_run24_eq)))

def box17503_4_gram940 : Tree 11 := .close 28 0x409880a5809450929582905292a1a981908182a021a0a28591849084954354a193814381408184a082a0a25053a851a850a840a1a381a081
private theorem box17503_4_gram940_checked : box17503_4_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram938_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram940_run (by decide +kernel)

def box17503_4_gram938 : Tree 11 := .split 6 0x904151a4918484a140a1a081 8 10 (-81023708771913) box17503_4_gram939 box17503_4_gram940
private theorem box17503_4_gram938_checked : box17503_4_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram937_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram938_run box17503_4_gram938_left_eq box17503_4_gram938_right_eq box17503_4_gram939_checked box17503_4_gram940_checked

private def box17503_4_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram937_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_4_gram941_run0 : Option (Grid 11) := box17503_4_gram941_run0Rows.map Grid.ofRows
private theorem box17503_4_gram941_run0_eq : (box17503_4_gram937_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_4_gram941_run0 := by decide +kernel

private theorem box17503_4_gram941_run : box17503_4_gram937_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_4_gram941_run0 :=
  box17503_4_gram941_run0_eq

private def box17503_4_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram941_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram941_left : Option (Grid 11) := box17503_4_gram941_leftRows.map Grid.ofRows
private theorem box17503_4_gram941_left_eq : splitChild? row17503Orientation.signs box17503_4_gram941_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram941_left := by decide +kernel

private def box17503_4_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram941_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram941_right : Option (Grid 11) := box17503_4_gram941_rightRows.map Grid.ofRows
private theorem box17503_4_gram941_right_eq : splitChild? row17503Orientation.signs box17503_4_gram941_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram941_right := by decide +kernel

private def box17503_4_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram941_left.bind (run row17503Orientation.signs 8 0x9041a28582a0a28591a49062605254a1a981408182a0a25053a851a850a884a1a381))).map Grid.toRows)
private def box17503_4_gram942_run0 : Option (Grid 11) := box17503_4_gram942_run0Rows.map Grid.ofRows
private theorem box17503_4_gram942_run0_eq : (box17503_4_gram941_left.bind (run row17503Orientation.signs 8 0x9041a28582a0a28591a49062605254a1a981408182a0a25053a851a850a884a1a381)) = box17503_4_gram942_run0 := by decide +kernel

private def box17503_4_gram942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram942_run0.bind (run row17503Orientation.signs 8 0x9041a28582a0a28591a49062605254a1a981))).map Grid.toRows)
private def box17503_4_gram942_run8 : Option (Grid 11) := box17503_4_gram942_run8Rows.map Grid.ofRows
private theorem box17503_4_gram942_run8_eq : (box17503_4_gram942_run0.bind (run row17503Orientation.signs 8 0x9041a28582a0a28591a49062605254a1a981)) = box17503_4_gram942_run8 := by decide +kernel

private def box17503_4_gram942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram942_run8.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_4_gram942_run16 : Option (Grid 11) := box17503_4_gram942_run16Rows.map Grid.ofRows
private theorem box17503_4_gram942_run16_eq : (box17503_4_gram942_run8.bind (run row17503Orientation.signs 1 0x9041)) = box17503_4_gram942_run16 := by decide +kernel

private theorem box17503_4_gram942_run : box17503_4_gram941_left.bind (run row17503Orientation.signs 17 0x9041a28582a0a28591a49062605254a1a981408182a0a25053a851a850a884a1a381) = box17503_4_gram942_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9041a28582a0a28591a49062605254a1a981408182a0a25053a851a850a884a1a381 box17503_4_gram942_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9041a28582a0a28591a49062605254a1a981 box17503_4_gram942_run8_eq (box17503_4_gram942_run16_eq))

private def box17503_4_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram942_run16 0 0 1 8 (109529425110978) false).map Grid.toRows)
private def box17503_4_gram942_left : Option (Grid 11) := box17503_4_gram942_leftRows.map Grid.ofRows
private theorem box17503_4_gram942_left_eq : splitChild? row17503Orientation.signs box17503_4_gram942_run16 0 0 1 8 (109529425110978) false = box17503_4_gram942_left := by decide +kernel

private def box17503_4_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram942_run16 0 0 1 8 (109529425110978) true).map Grid.toRows)
private def box17503_4_gram942_right : Option (Grid 11) := box17503_4_gram942_rightRows.map Grid.ofRows
private theorem box17503_4_gram942_right_eq : splitChild? row17503Orientation.signs box17503_4_gram942_run16 0 0 1 8 (109529425110978) true = box17503_4_gram942_right := by decide +kernel

private def box17503_4_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram942_left.bind (run row17503Orientation.signs 8 0x905292a1908121a0a9809180a920928591849084954384a193814381a08140818031))).map Grid.toRows)
private def box17503_4_gram943_run0 : Option (Grid 11) := box17503_4_gram943_run0Rows.map Grid.ofRows
private theorem box17503_4_gram943_run0_eq : (box17503_4_gram942_left.bind (run row17503Orientation.signs 8 0x905292a1908121a0a9809180a920928591849084954384a193814381a08140818031)) = box17503_4_gram943_run0 := by decide +kernel

private def box17503_4_gram943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram943_run0.bind (run row17503Orientation.signs 8 0x905292a1908121a0a9809180a92092859184))).map Grid.toRows)
private def box17503_4_gram943_run8 : Option (Grid 11) := box17503_4_gram943_run8Rows.map Grid.ofRows
private theorem box17503_4_gram943_run8_eq : (box17503_4_gram943_run0.bind (run row17503Orientation.signs 8 0x905292a1908121a0a9809180a92092859184)) = box17503_4_gram943_run8 := by decide +kernel

private def box17503_4_gram943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram943_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_4_gram943_run16 : Option (Grid 11) := box17503_4_gram943_run16Rows.map Grid.ofRows
private theorem box17503_4_gram943_run16_eq : (box17503_4_gram943_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_4_gram943_run16 := by decide +kernel

private theorem box17503_4_gram943_run : box17503_4_gram942_left.bind (run row17503Orientation.signs 17 0x905292a1908121a0a9809180a920928591849084954384a193814381a08140818031) = box17503_4_gram943_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x905292a1908121a0a9809180a920928591849084954384a193814381a08140818031 box17503_4_gram943_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a1908121a0a9809180a92092859184 box17503_4_gram943_run8_eq (box17503_4_gram943_run16_eq))

def box17503_4_gram943 : Tree 11 := .close 17 0x905292a1908121a0a9809180a920928591849084954384a193814381a08140818031
private theorem box17503_4_gram943_checked : box17503_4_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram942_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram943_run (by decide +kernel)

private def box17503_4_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram942_right.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a091849084a943954384a1a981a381938143818031))).map Grid.toRows)
private def box17503_4_gram944_run0 : Option (Grid 11) := box17503_4_gram944_run0Rows.map Grid.ofRows
private theorem box17503_4_gram944_run0_eq : (box17503_4_gram942_right.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a091849084a943954384a1a981a381938143818031)) = box17503_4_gram944_run0 := by decide +kernel

private def box17503_4_gram944_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram944_run0.bind (run row17503Orientation.signs 7 0x90a2905292a1908121a091849084))).map Grid.toRows)
private def box17503_4_gram944_run8 : Option (Grid 11) := box17503_4_gram944_run8Rows.map Grid.ofRows
private theorem box17503_4_gram944_run8_eq : (box17503_4_gram944_run0.bind (run row17503Orientation.signs 7 0x90a2905292a1908121a091849084)) = box17503_4_gram944_run8 := by decide +kernel

private theorem box17503_4_gram944_run : box17503_4_gram942_right.bind (run row17503Orientation.signs 15 0x90a2905292a1908121a091849084a943954384a1a981a381938143818031) = box17503_4_gram944_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a2905292a1908121a091849084a943954384a1a981a381938143818031 box17503_4_gram944_run0_eq (box17503_4_gram944_run8_eq)

def box17503_4_gram944 : Tree 11 := .close 15 0x90a2905292a1908121a091849084a943954384a1a981a381938143818031
private theorem box17503_4_gram944_checked : box17503_4_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram942_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram944_run (by decide +kernel)

def box17503_4_gram942 : Tree 11 := .split 17 0x9041a28582a0a28591a49062605254a1a981408182a0a25053a851a850a884a1a381 1 8 (109529425110978) box17503_4_gram943 box17503_4_gram944
private theorem box17503_4_gram942_checked : box17503_4_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram941_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram942_run box17503_4_gram942_left_eq box17503_4_gram942_right_eq box17503_4_gram943_checked box17503_4_gram944_checked

private def box17503_4_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram941_right.bind (run row17503Orientation.signs 8 0x809490525042429892859543938182a042a0a285918454a1438184a082a0a250431053a851a850a840a1a381a081))).map Grid.toRows)
private def box17503_4_gram945_run0 : Option (Grid 11) := box17503_4_gram945_run0Rows.map Grid.ofRows
private theorem box17503_4_gram945_run0_eq : (box17503_4_gram941_right.bind (run row17503Orientation.signs 8 0x809490525042429892859543938182a042a0a285918454a1438184a082a0a250431053a851a850a840a1a381a081)) = box17503_4_gram945_run0 := by decide +kernel

private def box17503_4_gram945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram945_run0.bind (run row17503Orientation.signs 8 0x809490525042429892859543938182a042a0a285918454a1438184a082a0))).map Grid.toRows)
private def box17503_4_gram945_run8 : Option (Grid 11) := box17503_4_gram945_run8Rows.map Grid.ofRows
private theorem box17503_4_gram945_run8_eq : (box17503_4_gram945_run0.bind (run row17503Orientation.signs 8 0x809490525042429892859543938182a042a0a285918454a1438184a082a0)) = box17503_4_gram945_run8 := by decide +kernel

private def box17503_4_gram945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram945_run8.bind (run row17503Orientation.signs 7 0x8094905250424298928595439381))).map Grid.toRows)
private def box17503_4_gram945_run16 : Option (Grid 11) := box17503_4_gram945_run16Rows.map Grid.ofRows
private theorem box17503_4_gram945_run16_eq : (box17503_4_gram945_run8.bind (run row17503Orientation.signs 7 0x8094905250424298928595439381)) = box17503_4_gram945_run16 := by decide +kernel

private theorem box17503_4_gram945_run : box17503_4_gram941_right.bind (run row17503Orientation.signs 23 0x809490525042429892859543938182a042a0a285918454a1438184a082a0a250431053a851a850a840a1a381a081) = box17503_4_gram945_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490525042429892859543938182a042a0a285918454a1438184a082a0a250431053a851a850a840a1a381a081 box17503_4_gram945_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490525042429892859543938182a042a0a285918454a1438184a082a0 box17503_4_gram945_run8_eq (box17503_4_gram945_run16_eq))

def box17503_4_gram945 : Tree 11 := .close 23 0x809490525042429892859543938182a042a0a285918454a1438184a082a0a250431053a851a850a840a1a381a081
private theorem box17503_4_gram945_checked : box17503_4_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram941_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram945_run (by decide +kernel)

def box17503_4_gram941 : Tree 11 := .split 2 0x51a4a041 8 10 (-81023708771913) box17503_4_gram942 box17503_4_gram945
private theorem box17503_4_gram941_checked : box17503_4_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram937_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram941_run box17503_4_gram941_left_eq box17503_4_gram941_right_eq box17503_4_gram942_checked box17503_4_gram945_checked

def box17503_4_gram937 : Tree 11 := .split 2 0xa0818031 1 10 (157919275764189) box17503_4_gram938 box17503_4_gram941
private theorem box17503_4_gram937_checked : box17503_4_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram936_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram937_run box17503_4_gram937_left_eq box17503_4_gram937_right_eq box17503_4_gram938_checked box17503_4_gram941_checked

private def box17503_4_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram936_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram946_run0 : Option (Grid 11) := box17503_4_gram946_run0Rows.map Grid.ofRows
private theorem box17503_4_gram946_run0_eq : (box17503_4_gram936_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram946_run0 := by decide +kernel

private theorem box17503_4_gram946_run : box17503_4_gram936_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram946_run0 :=
  box17503_4_gram946_run0_eq

private def box17503_4_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram946_run0 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram946_left : Option (Grid 11) := box17503_4_gram946_leftRows.map Grid.ofRows
private theorem box17503_4_gram946_left_eq : splitChild? row17503Orientation.signs box17503_4_gram946_run0 0 0 1 10 (157919275764189) false = box17503_4_gram946_left := by decide +kernel

private def box17503_4_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram946_run0 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram946_right : Option (Grid 11) := box17503_4_gram946_rightRows.map Grid.ofRows
private theorem box17503_4_gram946_right_eq : splitChild? row17503Orientation.signs box17503_4_gram946_run0 0 0 1 10 (157919275764189) true = box17503_4_gram946_right := by decide +kernel

private def box17503_4_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram946_left.bind (run row17503Orientation.signs 8 0x91a4a981903191a4a981938191a451a4))).map Grid.toRows)
private def box17503_4_gram947_run0 : Option (Grid 11) := box17503_4_gram947_run0Rows.map Grid.ofRows
private theorem box17503_4_gram947_run0_eq : (box17503_4_gram946_left.bind (run row17503Orientation.signs 8 0x91a4a981903191a4a981938191a451a4)) = box17503_4_gram947_run0 := by decide +kernel

private theorem box17503_4_gram947_run : box17503_4_gram946_left.bind (run row17503Orientation.signs 8 0x91a4a981903191a4a981938191a451a4) = box17503_4_gram947_run0 :=
  box17503_4_gram947_run0_eq

private def box17503_4_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram947_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram947_left : Option (Grid 11) := box17503_4_gram947_leftRows.map Grid.ofRows
private theorem box17503_4_gram947_left_eq : splitChild? row17503Orientation.signs box17503_4_gram947_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram947_left := by decide +kernel

private def box17503_4_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram947_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram947_right : Option (Grid 11) := box17503_4_gram947_rightRows.map Grid.ofRows
private theorem box17503_4_gram947_right_eq : splitChild? row17503Orientation.signs box17503_4_gram947_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram947_right := by decide +kernel

private def box17503_4_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram947_left.bind (run row17503Orientation.signs 7 0x54a1a25153a891a851a884a1a381))).map Grid.toRows)
private def box17503_4_gram948_run0 : Option (Grid 11) := box17503_4_gram948_run0Rows.map Grid.ofRows
private theorem box17503_4_gram948_run0_eq : (box17503_4_gram947_left.bind (run row17503Orientation.signs 7 0x54a1a25153a891a851a884a1a381)) = box17503_4_gram948_run0 := by decide +kernel

private theorem box17503_4_gram948_run : box17503_4_gram947_left.bind (run row17503Orientation.signs 7 0x54a1a25153a891a851a884a1a381) = box17503_4_gram948_run0 :=
  box17503_4_gram948_run0_eq

private def box17503_4_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram948_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram948_left : Option (Grid 11) := box17503_4_gram948_leftRows.map Grid.ofRows
private theorem box17503_4_gram948_left_eq : splitChild? row17503Orientation.signs box17503_4_gram948_run0 0 0 1 8 (134340177725078) false = box17503_4_gram948_left := by decide +kernel

private def box17503_4_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram948_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram948_right : Option (Grid 11) := box17503_4_gram948_rightRows.map Grid.ofRows
private theorem box17503_4_gram948_right_eq : splitChild? row17503Orientation.signs box17503_4_gram948_run0 0 0 1 8 (134340177725078) true = box17503_4_gram948_right := by decide +kernel

private def box17503_4_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram948_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285928591a4a943438182a0a25050a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram949_run0 : Option (Grid 11) := box17503_4_gram949_run0Rows.map Grid.ofRows
private theorem box17503_4_gram949_run0_eq : (box17503_4_gram948_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285928591a4a943438182a0a25050a8a985954384a1a38193814381a0818031)) = box17503_4_gram949_run0 := by decide +kernel

private def box17503_4_gram949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram949_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285928591a4a943438182a0a25050a8))).map Grid.toRows)
private def box17503_4_gram949_run8 : Option (Grid 11) := box17503_4_gram949_run8Rows.map Grid.ofRows
private theorem box17503_4_gram949_run8_eq : (box17503_4_gram949_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285928591a4a943438182a0a25050a8)) = box17503_4_gram949_run8 := by decide +kernel

private def box17503_4_gram949_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram949_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8))).map Grid.toRows)
private def box17503_4_gram949_run16 : Option (Grid 11) := box17503_4_gram949_run16Rows.map Grid.ofRows
private theorem box17503_4_gram949_run16_eq : (box17503_4_gram949_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8)) = box17503_4_gram949_run16 := by decide +kernel

private theorem box17503_4_gram949_run : box17503_4_gram948_left.bind (run row17503Orientation.signs 20 0x312032a921a993a8a285928591a4a943438182a0a25050a8a985954384a1a38193814381a0818031) = box17503_4_gram949_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a921a993a8a285928591a4a943438182a0a25050a8a985954384a1a38193814381a0818031 box17503_4_gram949_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a993a8a285928591a4a943438182a0a25050a8 box17503_4_gram949_run8_eq (box17503_4_gram949_run16_eq))

def box17503_4_gram949 : Tree 11 := .close 20 0x312032a921a993a8a285928591a4a943438182a0a25050a8a985954384a1a38193814381a0818031
private theorem box17503_4_gram949_checked : box17503_4_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram948_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram949_run (by decide +kernel)

private def box17503_4_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram948_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a94395439381438182a0215091a851a850a8a98591a4a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram950_run0 : Option (Grid 11) := box17503_4_gram950_run0Rows.map Grid.ofRows
private theorem box17503_4_gram950_run0_eq : (box17503_4_gram948_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a94395439381438182a0215091a851a850a8a98591a4a943954384a1a981a38193814381a0818031)) = box17503_4_gram950_run0 := by decide +kernel

private def box17503_4_gram950_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram950_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a94395439381438182a0215091a851a850a8a98591a4a943))).map Grid.toRows)
private def box17503_4_gram950_run8 : Option (Grid 11) := box17503_4_gram950_run8Rows.map Grid.ofRows
private theorem box17503_4_gram950_run8_eq : (box17503_4_gram950_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a94395439381438182a0215091a851a850a8a98591a4a943)) = box17503_4_gram950_run8 := by decide +kernel

private def box17503_4_gram950_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram950_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a943954393814381))).map Grid.toRows)
private def box17503_4_gram950_run16 : Option (Grid 11) := box17503_4_gram950_run16Rows.map Grid.ofRows
private theorem box17503_4_gram950_run16_eq : (box17503_4_gram950_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a943954393814381)) = box17503_4_gram950_run16 := by decide +kernel

private def box17503_4_gram950_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram950_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_4_gram950_run24 : Option (Grid 11) := box17503_4_gram950_run24Rows.map Grid.ofRows
private theorem box17503_4_gram950_run24_eq : (box17503_4_gram950_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_4_gram950_run24 := by decide +kernel

private theorem box17503_4_gram950_run : box17503_4_gram948_right.bind (run row17503Orientation.signs 28 0x321032a921a993a8a985a285928591a4a94395439381438182a0215091a851a850a8a98591a4a943954384a1a981a38193814381a0818031) = box17503_4_gram950_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a921a993a8a985a285928591a4a94395439381438182a0215091a851a850a8a98591a4a943954384a1a981a38193814381a0818031 box17503_4_gram950_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a8a985a285928591a4a94395439381438182a0215091a851a850a8a98591a4a943 box17503_4_gram950_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a8a985a285928591a4a943954393814381 box17503_4_gram950_run16_eq (box17503_4_gram950_run24_eq)))

def box17503_4_gram950 : Tree 11 := .close 28 0x321032a921a993a8a985a285928591a4a94395439381438182a0215091a851a850a8a98591a4a943954384a1a981a38193814381a0818031
private theorem box17503_4_gram950_checked : box17503_4_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram948_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram950_run (by decide +kernel)

def box17503_4_gram948 : Tree 11 := .split 7 0x54a1a25153a891a851a884a1a381 1 8 (134340177725078) box17503_4_gram949 box17503_4_gram950
private theorem box17503_4_gram948_checked : box17503_4_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram947_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram948_run box17503_4_gram948_left_eq box17503_4_gram948_right_eq box17503_4_gram949_checked box17503_4_gram950_checked

private def box17503_4_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram947_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_4_gram951_run0 : Option (Grid 11) := box17503_4_gram951_run0Rows.map Grid.ofRows
private theorem box17503_4_gram951_run0_eq : (box17503_4_gram947_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a381a081)) = box17503_4_gram951_run0 := by decide +kernel

private def box17503_4_gram951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram951_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_4_gram951_run8 : Option (Grid 11) := box17503_4_gram951_run8Rows.map Grid.ofRows
private theorem box17503_4_gram951_run8_eq : (box17503_4_gram951_run0.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_4_gram951_run8 := by decide +kernel

private theorem box17503_4_gram951_run : box17503_4_gram947_right.bind (run row17503Orientation.signs 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081) = box17503_4_gram951_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a054a1a25153a851a884a1a381a081 box17503_4_gram951_run0_eq (box17503_4_gram951_run8_eq)

private def box17503_4_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram951_run8 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram951_left : Option (Grid 11) := box17503_4_gram951_leftRows.map Grid.ofRows
private theorem box17503_4_gram951_left_eq : splitChild? row17503Orientation.signs box17503_4_gram951_run8 0 0 1 8 (134340177725078) false = box17503_4_gram951_left := by decide +kernel

private def box17503_4_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram951_run8 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram951_right : Option (Grid 11) := box17503_4_gram951_rightRows.map Grid.ofRows
private theorem box17503_4_gram951_right_eq : splitChild? row17503Orientation.signs box17503_4_gram951_run8 0 0 1 8 (134340177725078) true = box17503_4_gram951_right := by decide +kernel

private def box17503_4_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram951_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a050a89184954384a140a14381a0818031))).map Grid.toRows)
private def box17503_4_gram952_run0 : Option (Grid 11) := box17503_4_gram952_run0Rows.map Grid.ofRows
private theorem box17503_4_gram952_run0_eq : (box17503_4_gram951_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a050a89184954384a140a14381a0818031)) = box17503_4_gram952_run0 := by decide +kernel

private def box17503_4_gram952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram952_run0.bind (run row17503Orientation.signs 5 0x8094905292a1a98121a0))).map Grid.toRows)
private def box17503_4_gram952_run8 : Option (Grid 11) := box17503_4_gram952_run8Rows.map Grid.ofRows
private theorem box17503_4_gram952_run8_eq : (box17503_4_gram952_run0.bind (run row17503Orientation.signs 5 0x8094905292a1a98121a0)) = box17503_4_gram952_run8 := by decide +kernel

private theorem box17503_4_gram952_run : box17503_4_gram951_left.bind (run row17503Orientation.signs 13 0x8094905292a1a98121a050a89184954384a140a14381a0818031) = box17503_4_gram952_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8094905292a1a98121a050a89184954384a140a14381a0818031 box17503_4_gram952_run0_eq (box17503_4_gram952_run8_eq)

def box17503_4_gram952 : Tree 11 := .close 13 0x8094905292a1a98121a050a89184954384a140a14381a0818031
private theorem box17503_4_gram952_checked : box17503_4_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram951_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram952_run (by decide +kernel)

private def box17503_4_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram951_right.bind (run row17503Orientation.signs 8 0x8094905292a1408121a091a850a89184a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram953_run0 : Option (Grid 11) := box17503_4_gram953_run0Rows.map Grid.ofRows
private theorem box17503_4_gram953_run0_eq : (box17503_4_gram951_right.bind (run row17503Orientation.signs 8 0x8094905292a1408121a091a850a89184a943954384a1a981a38193814381a0818031)) = box17503_4_gram953_run0 := by decide +kernel

private def box17503_4_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram953_run0.bind (run row17503Orientation.signs 8 0x8094905292a1408121a091a850a89184a943))).map Grid.toRows)
private def box17503_4_gram953_run8 : Option (Grid 11) := box17503_4_gram953_run8Rows.map Grid.ofRows
private theorem box17503_4_gram953_run8_eq : (box17503_4_gram953_run0.bind (run row17503Orientation.signs 8 0x8094905292a1408121a091a850a89184a943)) = box17503_4_gram953_run8 := by decide +kernel

private def box17503_4_gram953_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram953_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_4_gram953_run16 : Option (Grid 11) := box17503_4_gram953_run16Rows.map Grid.ofRows
private theorem box17503_4_gram953_run16_eq : (box17503_4_gram953_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_4_gram953_run16 := by decide +kernel

private theorem box17503_4_gram953_run : box17503_4_gram951_right.bind (run row17503Orientation.signs 17 0x8094905292a1408121a091a850a89184a943954384a1a981a38193814381a0818031) = box17503_4_gram953_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905292a1408121a091a850a89184a943954384a1a981a38193814381a0818031 box17503_4_gram953_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a1408121a091a850a89184a943 box17503_4_gram953_run8_eq (box17503_4_gram953_run16_eq))

def box17503_4_gram953 : Tree 11 := .close 17 0x8094905292a1408121a091a850a89184a943954384a1a981a38193814381a0818031
private theorem box17503_4_gram953_checked : box17503_4_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram951_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram953_run (by decide +kernel)

def box17503_4_gram951 : Tree 11 := .split 11 0xa28582a0a28582a054a1a25153a851a884a1a381a081 1 8 (134340177725078) box17503_4_gram952 box17503_4_gram953
private theorem box17503_4_gram951_checked : box17503_4_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram947_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram951_run box17503_4_gram951_left_eq box17503_4_gram951_right_eq box17503_4_gram952_checked box17503_4_gram953_checked

def box17503_4_gram947 : Tree 11 := .split 8 0x91a4a981903191a4a981938191a451a4 8 10 (-81023708771913) box17503_4_gram948 box17503_4_gram951
private theorem box17503_4_gram947_checked : box17503_4_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram946_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram947_run box17503_4_gram947_left_eq box17503_4_gram947_right_eq box17503_4_gram948_checked box17503_4_gram951_checked

private def box17503_4_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram946_right.bind (run row17503Orientation.signs 7 0x91a451a454a1a98151a891a451a4))).map Grid.toRows)
private def box17503_4_gram954_run0 : Option (Grid 11) := box17503_4_gram954_run0Rows.map Grid.ofRows
private theorem box17503_4_gram954_run0_eq : (box17503_4_gram946_right.bind (run row17503Orientation.signs 7 0x91a451a454a1a98151a891a451a4)) = box17503_4_gram954_run0 := by decide +kernel

private theorem box17503_4_gram954_run : box17503_4_gram946_right.bind (run row17503Orientation.signs 7 0x91a451a454a1a98151a891a451a4) = box17503_4_gram954_run0 :=
  box17503_4_gram954_run0_eq

private def box17503_4_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram954_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram954_left : Option (Grid 11) := box17503_4_gram954_leftRows.map Grid.ofRows
private theorem box17503_4_gram954_left_eq : splitChild? row17503Orientation.signs box17503_4_gram954_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram954_left := by decide +kernel

private def box17503_4_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram954_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram954_right : Option (Grid 11) := box17503_4_gram954_rightRows.map Grid.ofRows
private theorem box17503_4_gram954_right_eq : splitChild? row17503Orientation.signs box17503_4_gram954_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram954_right := by decide +kernel

private def box17503_4_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram954_left.bind (run row17503Orientation.signs 8 0x9031504354a19381438153a891a851a884a140a1a381))).map Grid.toRows)
private def box17503_4_gram955_run0 : Option (Grid 11) := box17503_4_gram955_run0Rows.map Grid.ofRows
private theorem box17503_4_gram955_run0_eq : (box17503_4_gram954_left.bind (run row17503Orientation.signs 8 0x9031504354a19381438153a891a851a884a140a1a381)) = box17503_4_gram955_run0 := by decide +kernel

private def box17503_4_gram955_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram955_run0.bind (run row17503Orientation.signs 3 0x9031504354a1))).map Grid.toRows)
private def box17503_4_gram955_run8 : Option (Grid 11) := box17503_4_gram955_run8Rows.map Grid.ofRows
private theorem box17503_4_gram955_run8_eq : (box17503_4_gram955_run0.bind (run row17503Orientation.signs 3 0x9031504354a1)) = box17503_4_gram955_run8 := by decide +kernel

private theorem box17503_4_gram955_run : box17503_4_gram954_left.bind (run row17503Orientation.signs 11 0x9031504354a19381438153a891a851a884a140a1a381) = box17503_4_gram955_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9031504354a19381438153a891a851a884a140a1a381 box17503_4_gram955_run0_eq (box17503_4_gram955_run8_eq)

private def box17503_4_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram955_run8 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram955_left : Option (Grid 11) := box17503_4_gram955_leftRows.map Grid.ofRows
private theorem box17503_4_gram955_left_eq : splitChild? row17503Orientation.signs box17503_4_gram955_run8 0 0 1 8 (134340177725078) false = box17503_4_gram955_left := by decide +kernel

private def box17503_4_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram955_run8 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram955_right : Option (Grid 11) := box17503_4_gram955_rightRows.map Grid.ofRows
private theorem box17503_4_gram955_right_eq : splitChild? row17503Orientation.signs box17503_4_gram955_run8 0 0 1 8 (134340177725078) true = box17503_4_gram955_right := by decide +kernel

private def box17503_4_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram955_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a94395439381438182a0a250215050a8a98591a4a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram956_run0 : Option (Grid 11) := box17503_4_gram956_run0Rows.map Grid.ofRows
private theorem box17503_4_gram956_run0_eq : (box17503_4_gram955_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a94395439381438182a0a250215050a8a98591a4a943954384a1a38193814381a0818031)) = box17503_4_gram956_run0 := by decide +kernel

private def box17503_4_gram956_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram956_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a94395439381438182a0a250215050a8a98591a4))).map Grid.toRows)
private def box17503_4_gram956_run8 : Option (Grid 11) := box17503_4_gram956_run8Rows.map Grid.ofRows
private theorem box17503_4_gram956_run8_eq : (box17503_4_gram956_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a94395439381438182a0a250215050a8a98591a4)) = box17503_4_gram956_run8 := by decide +kernel

private def box17503_4_gram956_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram956_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a9439543))).map Grid.toRows)
private def box17503_4_gram956_run16 : Option (Grid 11) := box17503_4_gram956_run16Rows.map Grid.ofRows
private theorem box17503_4_gram956_run16_eq : (box17503_4_gram956_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a985a285928591a4a9439543)) = box17503_4_gram956_run16 := by decide +kernel

private def box17503_4_gram956_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram956_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_4_gram956_run24 : Option (Grid 11) := box17503_4_gram956_run24Rows.map Grid.ofRows
private theorem box17503_4_gram956_run24_eq : (box17503_4_gram956_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_4_gram956_run24 := by decide +kernel

private theorem box17503_4_gram956_run : box17503_4_gram955_left.bind (run row17503Orientation.signs 26 0x321032a921a993a8a985a285928591a4a94395439381438182a0a250215050a8a98591a4a943954384a1a38193814381a0818031) = box17503_4_gram956_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a993a8a985a285928591a4a94395439381438182a0a250215050a8a98591a4a943954384a1a38193814381a0818031 box17503_4_gram956_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a8a985a285928591a4a94395439381438182a0a250215050a8a98591a4 box17503_4_gram956_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a8a985a285928591a4a9439543 box17503_4_gram956_run16_eq (box17503_4_gram956_run24_eq)))

def box17503_4_gram956 : Tree 11 := .close 26 0x321032a921a993a8a985a285928591a4a94395439381438182a0a250215050a8a98591a4a943954384a1a38193814381a0818031
private theorem box17503_4_gram956_checked : box17503_4_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram955_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram956_run (by decide +kernel)

private def box17503_4_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram955_right.bind (run row17503Orientation.signs 8 0x109891a4905292a19081a251a9419180215095a85198a98591a4a943905292a1938143819081a251215095a891a851a850a8a98591a484a3a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram957_run0 : Option (Grid 11) := box17503_4_gram957_run0Rows.map Grid.ofRows
private theorem box17503_4_gram957_run0_eq : (box17503_4_gram955_right.bind (run row17503Orientation.signs 8 0x109891a4905292a19081a251a9419180215095a85198a98591a4a943905292a1938143819081a251215095a891a851a850a8a98591a484a3a943954384a1a38193814381a0818031)) = box17503_4_gram957_run0 := by decide +kernel

private def box17503_4_gram957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram957_run0.bind (run row17503Orientation.signs 8 0x109891a4905292a19081a251a9419180215095a85198a98591a4a943905292a1938143819081a251215095a891a851a850a8a98591a484a3))).map Grid.toRows)
private def box17503_4_gram957_run8 : Option (Grid 11) := box17503_4_gram957_run8Rows.map Grid.ofRows
private theorem box17503_4_gram957_run8_eq : (box17503_4_gram957_run0.bind (run row17503Orientation.signs 8 0x109891a4905292a19081a251a9419180215095a85198a98591a4a943905292a1938143819081a251215095a891a851a850a8a98591a484a3)) = box17503_4_gram957_run8 := by decide +kernel

private def box17503_4_gram957_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram957_run8.bind (run row17503Orientation.signs 8 0x109891a4905292a19081a251a9419180215095a85198a98591a4a943905292a1938143819081a251))).map Grid.toRows)
private def box17503_4_gram957_run16 : Option (Grid 11) := box17503_4_gram957_run16Rows.map Grid.ofRows
private theorem box17503_4_gram957_run16_eq : (box17503_4_gram957_run8.bind (run row17503Orientation.signs 8 0x109891a4905292a19081a251a9419180215095a85198a98591a4a943905292a1938143819081a251)) = box17503_4_gram957_run16 := by decide +kernel

private def box17503_4_gram957_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram957_run16.bind (run row17503Orientation.signs 8 0x109891a4905292a19081a251a9419180215095a85198a985))).map Grid.toRows)
private def box17503_4_gram957_run24 : Option (Grid 11) := box17503_4_gram957_run24Rows.map Grid.ofRows
private theorem box17503_4_gram957_run24_eq : (box17503_4_gram957_run16.bind (run row17503Orientation.signs 8 0x109891a4905292a19081a251a9419180215095a85198a985)) = box17503_4_gram957_run24 := by decide +kernel

private def box17503_4_gram957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram957_run24.bind (run row17503Orientation.signs 4 0x109891a4905292a1))).map Grid.toRows)
private def box17503_4_gram957_run32 : Option (Grid 11) := box17503_4_gram957_run32Rows.map Grid.ofRows
private theorem box17503_4_gram957_run32_eq : (box17503_4_gram957_run24.bind (run row17503Orientation.signs 4 0x109891a4905292a1)) = box17503_4_gram957_run32 := by decide +kernel

private theorem box17503_4_gram957_run : box17503_4_gram955_right.bind (run row17503Orientation.signs 36 0x109891a4905292a19081a251a9419180215095a85198a98591a4a943905292a1938143819081a251215095a891a851a850a8a98591a484a3a943954384a1a38193814381a0818031) = box17503_4_gram957_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x109891a4905292a19081a251a9419180215095a85198a98591a4a943905292a1938143819081a251215095a891a851a850a8a98591a484a3a943954384a1a38193814381a0818031 box17503_4_gram957_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x109891a4905292a19081a251a9419180215095a85198a98591a4a943905292a1938143819081a251215095a891a851a850a8a98591a484a3 box17503_4_gram957_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x109891a4905292a19081a251a9419180215095a85198a98591a4a943905292a1938143819081a251 box17503_4_gram957_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x109891a4905292a19081a251a9419180215095a85198a985 box17503_4_gram957_run24_eq (box17503_4_gram957_run32_eq))))

def box17503_4_gram957 : Tree 11 := .close 36 0x109891a4905292a19081a251a9419180215095a85198a98591a4a943905292a1938143819081a251215095a891a851a850a8a98591a484a3a943954384a1a38193814381a0818031
private theorem box17503_4_gram957_checked : box17503_4_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram955_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram957_run (by decide +kernel)

def box17503_4_gram955 : Tree 11 := .split 11 0x9031504354a19381438153a891a851a884a140a1a381 1 8 (134340177725078) box17503_4_gram956 box17503_4_gram957
private theorem box17503_4_gram955_checked : box17503_4_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram954_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram955_run box17503_4_gram955_left_eq box17503_4_gram955_right_eq box17503_4_gram956_checked box17503_4_gram957_checked

private def box17503_4_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram954_right.bind (run row17503Orientation.signs 5 0x54a153a851a884a1a381))).map Grid.toRows)
private def box17503_4_gram958_run0 : Option (Grid 11) := box17503_4_gram958_run0Rows.map Grid.ofRows
private theorem box17503_4_gram958_run0_eq : (box17503_4_gram954_right.bind (run row17503Orientation.signs 5 0x54a153a851a884a1a381)) = box17503_4_gram958_run0 := by decide +kernel

private theorem box17503_4_gram958_run : box17503_4_gram954_right.bind (run row17503Orientation.signs 5 0x54a153a851a884a1a381) = box17503_4_gram958_run0 :=
  box17503_4_gram958_run0_eq

private def box17503_4_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram958_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram958_left : Option (Grid 11) := box17503_4_gram958_leftRows.map Grid.ofRows
private theorem box17503_4_gram958_left_eq : splitChild? row17503Orientation.signs box17503_4_gram958_run0 0 0 1 8 (134340177725078) false = box17503_4_gram958_left := by decide +kernel

private def box17503_4_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram958_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram958_right : Option (Grid 11) := box17503_4_gram958_rightRows.map Grid.ofRows
private theorem box17503_4_gram958_right_eq : splitChild? row17503Orientation.signs box17503_4_gram958_run0 0 0 1 8 (134340177725078) true = box17503_4_gram958_right := by decide +kernel

private def box17503_4_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram958_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285a9439543438182a0a25093a850a89184a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram959_run0 : Option (Grid 11) := box17503_4_gram959_run0Rows.map Grid.ofRows
private theorem box17503_4_gram959_run0_eq : (box17503_4_gram958_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285a9439543438182a0a25093a850a89184a94384a1a981a38193814381a0818031)) = box17503_4_gram959_run0 := by decide +kernel

private def box17503_4_gram959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram959_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285a9439543438182a0a25093a850a89184))).map Grid.toRows)
private def box17503_4_gram959_run8 : Option (Grid 11) := box17503_4_gram959_run8Rows.map Grid.ofRows
private theorem box17503_4_gram959_run8_eq : (box17503_4_gram959_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285a9439543438182a0a25093a850a89184)) = box17503_4_gram959_run8 := by decide +kernel

private def box17503_4_gram959_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram959_run8.bind (run row17503Orientation.signs 6 0x312032a921a993a8a985a285))).map Grid.toRows)
private def box17503_4_gram959_run16 : Option (Grid 11) := box17503_4_gram959_run16Rows.map Grid.ofRows
private theorem box17503_4_gram959_run16_eq : (box17503_4_gram959_run8.bind (run row17503Orientation.signs 6 0x312032a921a993a8a985a285)) = box17503_4_gram959_run16 := by decide +kernel

private theorem box17503_4_gram959_run : box17503_4_gram958_left.bind (run row17503Orientation.signs 22 0x312032a921a993a8a985a285a9439543438182a0a25093a850a89184a94384a1a981a38193814381a0818031) = box17503_4_gram959_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a921a993a8a985a285a9439543438182a0a25093a850a89184a94384a1a981a38193814381a0818031 box17503_4_gram959_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a993a8a985a285a9439543438182a0a25093a850a89184 box17503_4_gram959_run8_eq (box17503_4_gram959_run16_eq))

def box17503_4_gram959 : Tree 11 := .close 22 0x312032a921a993a8a985a285a9439543438182a0a25093a850a89184a94384a1a981a38193814381a0818031
private theorem box17503_4_gram959_checked : box17503_4_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram958_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram959_run (by decide +kernel)

private def box17503_4_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram958_right.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a4a943438182a0a25095a893a850a8a985a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram960_run0 : Option (Grid 11) := box17503_4_gram960_run0Rows.map Grid.ofRows
private theorem box17503_4_gram960_run0_eq : (box17503_4_gram958_right.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a4a943438182a0a25095a893a850a8a985a943954384a1a981a38193814381a0818031)) = box17503_4_gram960_run0 := by decide +kernel

private def box17503_4_gram960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram960_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a4a943438182a0a25095a893a850a8a985a943))).map Grid.toRows)
private def box17503_4_gram960_run8 : Option (Grid 11) := box17503_4_gram960_run8Rows.map Grid.ofRows
private theorem box17503_4_gram960_run8_eq : (box17503_4_gram960_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a985a28591a4a943438182a0a25095a893a850a8a985a943)) = box17503_4_gram960_run8 := by decide +kernel

private def box17503_4_gram960_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram960_run8.bind (run row17503Orientation.signs 7 0x312032a921a9a985a28591a4a943))).map Grid.toRows)
private def box17503_4_gram960_run16 : Option (Grid 11) := box17503_4_gram960_run16Rows.map Grid.ofRows
private theorem box17503_4_gram960_run16_eq : (box17503_4_gram960_run8.bind (run row17503Orientation.signs 7 0x312032a921a9a985a28591a4a943)) = box17503_4_gram960_run16 := by decide +kernel

private theorem box17503_4_gram960_run : box17503_4_gram958_right.bind (run row17503Orientation.signs 23 0x312032a921a9a985a28591a4a943438182a0a25095a893a850a8a985a943954384a1a981a38193814381a0818031) = box17503_4_gram960_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312032a921a9a985a28591a4a943438182a0a25095a893a850a8a985a943954384a1a981a38193814381a0818031 box17503_4_gram960_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a9a985a28591a4a943438182a0a25095a893a850a8a985a943 box17503_4_gram960_run8_eq (box17503_4_gram960_run16_eq))

def box17503_4_gram960 : Tree 11 := .close 23 0x312032a921a9a985a28591a4a943438182a0a25095a893a850a8a985a943954384a1a981a38193814381a0818031
private theorem box17503_4_gram960_checked : box17503_4_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram958_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram960_run (by decide +kernel)

def box17503_4_gram958 : Tree 11 := .split 5 0x54a153a851a884a1a381 1 8 (134340177725078) box17503_4_gram959 box17503_4_gram960
private theorem box17503_4_gram958_checked : box17503_4_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram954_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram958_run box17503_4_gram958_left_eq box17503_4_gram958_right_eq box17503_4_gram959_checked box17503_4_gram960_checked

def box17503_4_gram954 : Tree 11 := .split 7 0x91a451a454a1a98151a891a451a4 8 10 (-81023708771913) box17503_4_gram955 box17503_4_gram958
private theorem box17503_4_gram954_checked : box17503_4_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram946_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram954_run box17503_4_gram954_left_eq box17503_4_gram954_right_eq box17503_4_gram955_checked box17503_4_gram958_checked

def box17503_4_gram946 : Tree 11 := .split 1 0x8031 1 10 (157919275764189) box17503_4_gram947 box17503_4_gram954
private theorem box17503_4_gram946_checked : box17503_4_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram936_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram946_run box17503_4_gram946_left_eq box17503_4_gram946_right_eq box17503_4_gram947_checked box17503_4_gram954_checked

def box17503_4_gram936 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram937 box17503_4_gram946
private theorem box17503_4_gram936_checked : box17503_4_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram935_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram936_run box17503_4_gram936_left_eq box17503_4_gram936_right_eq box17503_4_gram937_checked box17503_4_gram946_checked

private theorem box17503_4_gram961_run : box17503_4_gram935_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram935_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram935_right

private def box17503_4_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram935_right 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram961_left : Option (Grid 11) := box17503_4_gram961_leftRows.map Grid.ofRows
private theorem box17503_4_gram961_left_eq : splitChild? row17503Orientation.signs box17503_4_gram935_right 0 0 1 8 (121934801418028) false = box17503_4_gram961_left := by decide +kernel

private def box17503_4_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram935_right 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram961_right : Option (Grid 11) := box17503_4_gram961_rightRows.map Grid.ofRows
private theorem box17503_4_gram961_right_eq : splitChild? row17503Orientation.signs box17503_4_gram935_right 0 0 1 8 (121934801418028) true = box17503_4_gram961_right := by decide +kernel

private def box17503_4_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram961_left.bind (run row17503Orientation.signs 6 0x4081908384a19381a0818031))).map Grid.toRows)
private def box17503_4_gram962_run0 : Option (Grid 11) := box17503_4_gram962_run0Rows.map Grid.ofRows
private theorem box17503_4_gram962_run0_eq : (box17503_4_gram961_left.bind (run row17503Orientation.signs 6 0x4081908384a19381a0818031)) = box17503_4_gram962_run0 := by decide +kernel

private theorem box17503_4_gram962_run : box17503_4_gram961_left.bind (run row17503Orientation.signs 6 0x4081908384a19381a0818031) = box17503_4_gram962_run0 :=
  box17503_4_gram962_run0_eq

private def box17503_4_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram962_run0 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram962_left : Option (Grid 11) := box17503_4_gram962_leftRows.map Grid.ofRows
private theorem box17503_4_gram962_left_eq : splitChild? row17503Orientation.signs box17503_4_gram962_run0 0 0 1 10 (157919275764189) false = box17503_4_gram962_left := by decide +kernel

private def box17503_4_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram962_run0 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram962_right : Option (Grid 11) := box17503_4_gram962_rightRows.map Grid.ofRows
private theorem box17503_4_gram962_right_eq : splitChild? row17503Orientation.signs box17503_4_gram962_run0 0 0 1 10 (157919275764189) true = box17503_4_gram962_right := by decide +kernel

private def box17503_4_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram962_left.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a2859184954354a1938184a082a0a250a310431053a851a850a851a4918440a1a381a08184a0))).map Grid.toRows)
private def box17503_4_gram963_run0 : Option (Grid 11) := box17503_4_gram963_run0Rows.map Grid.ofRows
private theorem box17503_4_gram963_run0_eq : (box17503_4_gram962_left.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a2859184954354a1938184a082a0a250a310431053a851a850a851a4918440a1a381a08184a0)) = box17503_4_gram963_run0 := by decide +kernel

private def box17503_4_gram963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram963_run0.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a2859184954354a1938184a082a0a250a310431053a8))).map Grid.toRows)
private def box17503_4_gram963_run8 : Option (Grid 11) := box17503_4_gram963_run8Rows.map Grid.ofRows
private theorem box17503_4_gram963_run8_eq : (box17503_4_gram963_run0.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a2859184954354a1938184a082a0a250a310431053a8)) = box17503_4_gram963_run8 := by decide +kernel

private def box17503_4_gram963_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram963_run8.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a28591849543))).map Grid.toRows)
private def box17503_4_gram963_run16 : Option (Grid 11) := box17503_4_gram963_run16Rows.map Grid.ofRows
private theorem box17503_4_gram963_run16_eq : (box17503_4_gram963_run8.bind (run row17503Orientation.signs 8 0x80949052923132a021a0a28591849543)) = box17503_4_gram963_run16 := by decide +kernel

private theorem box17503_4_gram963_run : box17503_4_gram962_left.bind (run row17503Orientation.signs 24 0x80949052923132a021a0a2859184954354a1938184a082a0a250a310431053a851a850a851a4918440a1a381a08184a0) = box17503_4_gram963_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x80949052923132a021a0a2859184954354a1938184a082a0a250a310431053a851a850a851a4918440a1a381a08184a0 box17503_4_gram963_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x80949052923132a021a0a2859184954354a1938184a082a0a250a310431053a8 box17503_4_gram963_run8_eq (box17503_4_gram963_run16_eq))

def box17503_4_gram963 : Tree 11 := .close 24 0x80949052923132a021a0a2859184954354a1938184a082a0a250a310431053a851a850a851a4918440a1a381a08184a0
private theorem box17503_4_gram963_checked : box17503_4_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram962_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram963_run (by decide +kernel)

private def box17503_4_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram962_right.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a2859285954382a042a053a8a28554a1438184a082a0a250a310431051a850a851a440a1a0415480))).map Grid.toRows)
private def box17503_4_gram964_run0 : Option (Grid 11) := box17503_4_gram964_run0Rows.map Grid.ofRows
private theorem box17503_4_gram964_run0_eq : (box17503_4_gram962_right.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a2859285954382a042a053a8a28554a1438184a082a0a250a310431051a850a851a440a1a0415480)) = box17503_4_gram964_run0 := by decide +kernel

private def box17503_4_gram964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram964_run0.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a2859285954382a042a053a8a28554a1438184a082a0a250))).map Grid.toRows)
private def box17503_4_gram964_run8 : Option (Grid 11) := box17503_4_gram964_run8Rows.map Grid.ofRows
private theorem box17503_4_gram964_run8_eq : (box17503_4_gram964_run0.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a2859285954382a042a053a8a28554a1438184a082a0a250)) = box17503_4_gram964_run8 := by decide +kernel

private def box17503_4_gram964_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram964_run8.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a2859285954382a0))).map Grid.toRows)
private def box17503_4_gram964_run16 : Option (Grid 11) := box17503_4_gram964_run16Rows.map Grid.ofRows
private theorem box17503_4_gram964_run16_eq : (box17503_4_gram964_run8.bind (run row17503Orientation.signs 8 0xa14221a0a2404298a2859285954382a0)) = box17503_4_gram964_run16 := by decide +kernel

private theorem box17503_4_gram964_run : box17503_4_gram962_right.bind (run row17503Orientation.signs 24 0xa14221a0a2404298a2859285954382a042a053a8a28554a1438184a082a0a250a310431051a850a851a440a1a0415480) = box17503_4_gram964_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa14221a0a2404298a2859285954382a042a053a8a28554a1438184a082a0a250a310431051a850a851a440a1a0415480 box17503_4_gram964_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa14221a0a2404298a2859285954382a042a053a8a28554a1438184a082a0a250 box17503_4_gram964_run8_eq (box17503_4_gram964_run16_eq))

def box17503_4_gram964 : Tree 11 := .close 24 0xa14221a0a2404298a2859285954382a042a053a8a28554a1438184a082a0a250a310431051a850a851a440a1a0415480
private theorem box17503_4_gram964_checked : box17503_4_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram962_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram964_run (by decide +kernel)

def box17503_4_gram962 : Tree 11 := .split 6 0x4081908384a19381a0818031 1 10 (157919275764189) box17503_4_gram963 box17503_4_gram964
private theorem box17503_4_gram962_checked : box17503_4_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram961_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram962_run box17503_4_gram962_left_eq box17503_4_gram962_right_eq box17503_4_gram963_checked box17503_4_gram964_checked

private def box17503_4_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram961_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram965_run0 : Option (Grid 11) := box17503_4_gram965_run0Rows.map Grid.ofRows
private theorem box17503_4_gram965_run0_eq : (box17503_4_gram961_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram965_run0 := by decide +kernel

private theorem box17503_4_gram965_run : box17503_4_gram961_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram965_run0 :=
  box17503_4_gram965_run0_eq

private def box17503_4_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram965_run0 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram965_left : Option (Grid 11) := box17503_4_gram965_leftRows.map Grid.ofRows
private theorem box17503_4_gram965_left_eq : splitChild? row17503Orientation.signs box17503_4_gram965_run0 0 0 1 10 (157919275764189) false = box17503_4_gram965_left := by decide +kernel

private def box17503_4_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram965_run0 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram965_right : Option (Grid 11) := box17503_4_gram965_rightRows.map Grid.ofRows
private theorem box17503_4_gram965_right_eq : splitChild? row17503Orientation.signs box17503_4_gram965_run0 0 0 1 10 (157919275764189) true = box17503_4_gram965_right := by decide +kernel

private def box17503_4_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram965_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a25151a851a4a081))).map Grid.toRows)
private def box17503_4_gram966_run0 : Option (Grid 11) := box17503_4_gram966_run0Rows.map Grid.ofRows
private theorem box17503_4_gram966_run0_eq : (box17503_4_gram965_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a25151a851a4a081)) = box17503_4_gram966_run0 := by decide +kernel

private def box17503_4_gram966_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram966_run0.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_4_gram966_run8 : Option (Grid 11) := box17503_4_gram966_run8Rows.map Grid.ofRows
private theorem box17503_4_gram966_run8_eq : (box17503_4_gram966_run0.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_4_gram966_run8 := by decide +kernel

private theorem box17503_4_gram966_run : box17503_4_gram965_left.bind (run row17503Orientation.signs 9 0x82a0a28582a0a28582a0a25151a851a4a081) = box17503_4_gram966_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x82a0a28582a0a28582a0a25151a851a4a081 box17503_4_gram966_run0_eq (box17503_4_gram966_run8_eq)

private def box17503_4_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram966_run8 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram966_left : Option (Grid 11) := box17503_4_gram966_leftRows.map Grid.ofRows
private theorem box17503_4_gram966_left_eq : splitChild? row17503Orientation.signs box17503_4_gram966_run8 0 0 8 10 (-55391853107821) false = box17503_4_gram966_left := by decide +kernel

private def box17503_4_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram966_run8 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram966_right : Option (Grid 11) := box17503_4_gram966_rightRows.map Grid.ofRows
private theorem box17503_4_gram966_right_eq : splitChild? row17503Orientation.signs box17503_4_gram966_run8 0 0 8 10 (-55391853107821) true = box17503_4_gram966_right := by decide +kernel

private def box17503_4_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram966_left.bind (run row17503Orientation.signs 8 0x903154a1938153a851a8a285918484a1a381))).map Grid.toRows)
private def box17503_4_gram967_run0 : Option (Grid 11) := box17503_4_gram967_run0Rows.map Grid.ofRows
private theorem box17503_4_gram967_run0_eq : (box17503_4_gram966_left.bind (run row17503Orientation.signs 8 0x903154a1938153a851a8a285918484a1a381)) = box17503_4_gram967_run0 := by decide +kernel

private def box17503_4_gram967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram967_run0.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_4_gram967_run8 : Option (Grid 11) := box17503_4_gram967_run8Rows.map Grid.ofRows
private theorem box17503_4_gram967_run8_eq : (box17503_4_gram967_run0.bind (run row17503Orientation.signs 1 0x9031)) = box17503_4_gram967_run8 := by decide +kernel

private theorem box17503_4_gram967_run : box17503_4_gram966_left.bind (run row17503Orientation.signs 9 0x903154a1938153a851a8a285918484a1a381) = box17503_4_gram967_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x903154a1938153a851a8a285918484a1a381 box17503_4_gram967_run0_eq (box17503_4_gram967_run8_eq)

private def box17503_4_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram967_run8 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram967_left : Option (Grid 11) := box17503_4_gram967_leftRows.map Grid.ofRows
private theorem box17503_4_gram967_left_eq : splitChild? row17503Orientation.signs box17503_4_gram967_run8 0 0 1 8 (134340177725078) false = box17503_4_gram967_left := by decide +kernel

private def box17503_4_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram967_run8 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram967_right : Option (Grid 11) := box17503_4_gram967_rightRows.map Grid.ofRows
private theorem box17503_4_gram967_right_eq : splitChild? row17503Orientation.signs box17503_4_gram967_run8 0 0 1 8 (134340177725078) true = box17503_4_gram967_right := by decide +kernel

private def box17503_4_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram967_left.bind (run row17503Orientation.signs 8 0x105350929582905292a1a981908182a021a053a850a891849084954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram968_run0 : Option (Grid 11) := box17503_4_gram968_run0Rows.map Grid.ofRows
private theorem box17503_4_gram968_run0_eq : (box17503_4_gram967_left.bind (run row17503Orientation.signs 8 0x105350929582905292a1a981908182a021a053a850a891849084954384a140a1a38193814381a0818031)) = box17503_4_gram968_run0 := by decide +kernel

private def box17503_4_gram968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram968_run0.bind (run row17503Orientation.signs 8 0x105350929582905292a1a981908182a021a053a850a891849084))).map Grid.toRows)
private def box17503_4_gram968_run8 : Option (Grid 11) := box17503_4_gram968_run8Rows.map Grid.ofRows
private theorem box17503_4_gram968_run8_eq : (box17503_4_gram968_run0.bind (run row17503Orientation.signs 8 0x105350929582905292a1a981908182a021a053a850a891849084)) = box17503_4_gram968_run8 := by decide +kernel

private def box17503_4_gram968_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram968_run8.bind (run row17503Orientation.signs 5 0x105350929582905292a1))).map Grid.toRows)
private def box17503_4_gram968_run16 : Option (Grid 11) := box17503_4_gram968_run16Rows.map Grid.ofRows
private theorem box17503_4_gram968_run16_eq : (box17503_4_gram968_run8.bind (run row17503Orientation.signs 5 0x105350929582905292a1)) = box17503_4_gram968_run16 := by decide +kernel

private theorem box17503_4_gram968_run : box17503_4_gram967_left.bind (run row17503Orientation.signs 21 0x105350929582905292a1a981908182a021a053a850a891849084954384a140a1a38193814381a0818031) = box17503_4_gram968_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x105350929582905292a1a981908182a021a053a850a891849084954384a140a1a38193814381a0818031 box17503_4_gram968_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x105350929582905292a1a981908182a021a053a850a891849084 box17503_4_gram968_run8_eq (box17503_4_gram968_run16_eq))

def box17503_4_gram968 : Tree 11 := .close 21 0x105350929582905292a1a981908182a021a053a850a891849084954384a140a1a38193814381a0818031
private theorem box17503_4_gram968_checked : box17503_4_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram967_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram968_run (by decide +kernel)

private def box17503_4_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram967_right.bind (run row17503Orientation.signs 8 0x80949052408150a89285954384a193814381))).map Grid.toRows)
private def box17503_4_gram969_run0 : Option (Grid 11) := box17503_4_gram969_run0Rows.map Grid.ofRows
private theorem box17503_4_gram969_run0_eq : (box17503_4_gram967_right.bind (run row17503Orientation.signs 8 0x80949052408150a89285954384a193814381)) = box17503_4_gram969_run0 := by decide +kernel

private def box17503_4_gram969_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram969_run0.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_4_gram969_run8 : Option (Grid 11) := box17503_4_gram969_run8Rows.map Grid.ofRows
private theorem box17503_4_gram969_run8_eq : (box17503_4_gram969_run0.bind (run row17503Orientation.signs 1 0x8094)) = box17503_4_gram969_run8 := by decide +kernel

private theorem box17503_4_gram969_run : box17503_4_gram967_right.bind (run row17503Orientation.signs 9 0x80949052408150a89285954384a193814381) = box17503_4_gram969_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x80949052408150a89285954384a193814381 box17503_4_gram969_run0_eq (box17503_4_gram969_run8_eq)

def box17503_4_gram969 : Tree 11 := .close 9 0x80949052408150a89285954384a193814381
private theorem box17503_4_gram969_checked : box17503_4_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram967_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram969_run (by decide +kernel)

def box17503_4_gram967 : Tree 11 := .split 9 0x903154a1938153a851a8a285918484a1a381 1 8 (134340177725078) box17503_4_gram968 box17503_4_gram969
private theorem box17503_4_gram967_checked : box17503_4_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram966_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram967_run box17503_4_gram967_left_eq box17503_4_gram967_right_eq box17503_4_gram968_checked box17503_4_gram969_checked

private def box17503_4_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram966_right.bind (run row17503Orientation.signs 8 0x8094905292a1a9819031a28591a49543a98254a192a1a9819381438182a021a053a851a850a8a285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_4_gram970_run0 : Option (Grid 11) := box17503_4_gram970_run0Rows.map Grid.ofRows
private theorem box17503_4_gram970_run0_eq : (box17503_4_gram966_right.bind (run row17503Orientation.signs 8 0x8094905292a1a9819031a28591a49543a98254a192a1a9819381438182a021a053a851a850a8a285918484a140a1a381a08182a0)) = box17503_4_gram970_run0 := by decide +kernel

private def box17503_4_gram970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram970_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9819031a28591a49543a98254a192a1a9819381438182a021a053a851a8))).map Grid.toRows)
private def box17503_4_gram970_run8 : Option (Grid 11) := box17503_4_gram970_run8Rows.map Grid.ofRows
private theorem box17503_4_gram970_run8_eq : (box17503_4_gram970_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9819031a28591a49543a98254a192a1a9819381438182a021a053a851a8)) = box17503_4_gram970_run8 := by decide +kernel

private def box17503_4_gram970_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram970_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a9819031a28591a49543a98254a1))).map Grid.toRows)
private def box17503_4_gram970_run16 : Option (Grid 11) := box17503_4_gram970_run16Rows.map Grid.ofRows
private theorem box17503_4_gram970_run16_eq : (box17503_4_gram970_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a9819031a28591a49543a98254a1)) = box17503_4_gram970_run16 := by decide +kernel

private def box17503_4_gram970_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram970_run16.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_4_gram970_run24 : Option (Grid 11) := box17503_4_gram970_run24Rows.map Grid.ofRows
private theorem box17503_4_gram970_run24_eq : (box17503_4_gram970_run16.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_4_gram970_run24 := by decide +kernel

private theorem box17503_4_gram970_run : box17503_4_gram966_right.bind (run row17503Orientation.signs 26 0x8094905292a1a9819031a28591a49543a98254a192a1a9819381438182a021a053a851a850a8a285918484a140a1a381a08182a0) = box17503_4_gram970_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8094905292a1a9819031a28591a49543a98254a192a1a9819381438182a021a053a851a850a8a285918484a140a1a381a08182a0 box17503_4_gram970_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8094905292a1a9819031a28591a49543a98254a192a1a9819381438182a021a053a851a8 box17503_4_gram970_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a1a9819031a28591a49543a98254a1 box17503_4_gram970_run16_eq (box17503_4_gram970_run24_eq)))

def box17503_4_gram970 : Tree 11 := .close 26 0x8094905292a1a9819031a28591a49543a98254a192a1a9819381438182a021a053a851a850a8a285918484a140a1a381a08182a0
private theorem box17503_4_gram970_checked : box17503_4_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram966_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram970_run (by decide +kernel)

def box17503_4_gram966 : Tree 11 := .split 9 0x82a0a28582a0a28582a0a25151a851a4a081 8 10 (-55391853107821) box17503_4_gram967 box17503_4_gram970
private theorem box17503_4_gram966_checked : box17503_4_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram965_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram966_run box17503_4_gram966_left_eq box17503_4_gram966_right_eq box17503_4_gram967_checked box17503_4_gram970_checked

private def box17503_4_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram965_right.bind (run row17503Orientation.signs 2 0x51a4a081))).map Grid.toRows)
private def box17503_4_gram971_run0 : Option (Grid 11) := box17503_4_gram971_run0Rows.map Grid.ofRows
private theorem box17503_4_gram971_run0_eq : (box17503_4_gram965_right.bind (run row17503Orientation.signs 2 0x51a4a081)) = box17503_4_gram971_run0 := by decide +kernel

private theorem box17503_4_gram971_run : box17503_4_gram965_right.bind (run row17503Orientation.signs 2 0x51a4a081) = box17503_4_gram971_run0 :=
  box17503_4_gram971_run0_eq

private def box17503_4_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram971_run0 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram971_left : Option (Grid 11) := box17503_4_gram971_leftRows.map Grid.ofRows
private theorem box17503_4_gram971_left_eq : splitChild? row17503Orientation.signs box17503_4_gram971_run0 0 0 8 10 (-55391853107821) false = box17503_4_gram971_left := by decide +kernel

private def box17503_4_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram971_run0 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram971_right : Option (Grid 11) := box17503_4_gram971_rightRows.map Grid.ofRows
private theorem box17503_4_gram971_right_eq : splitChild? row17503Orientation.signs box17503_4_gram971_run0 0 0 8 10 (-55391853107821) true = box17503_4_gram971_right := by decide +kernel

private def box17503_4_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram971_left.bind (run row17503Orientation.signs 4 0xa28582a0a25151a8))).map Grid.toRows)
private def box17503_4_gram972_run0 : Option (Grid 11) := box17503_4_gram972_run0Rows.map Grid.ofRows
private theorem box17503_4_gram972_run0_eq : (box17503_4_gram971_left.bind (run row17503Orientation.signs 4 0xa28582a0a25151a8)) = box17503_4_gram972_run0 := by decide +kernel

private theorem box17503_4_gram972_run : box17503_4_gram971_left.bind (run row17503Orientation.signs 4 0xa28582a0a25151a8) = box17503_4_gram972_run0 :=
  box17503_4_gram972_run0_eq

private def box17503_4_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram972_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram972_left : Option (Grid 11) := box17503_4_gram972_leftRows.map Grid.ofRows
private theorem box17503_4_gram972_left_eq : splitChild? row17503Orientation.signs box17503_4_gram972_run0 0 0 1 8 (134340177725078) false = box17503_4_gram972_left := by decide +kernel

private def box17503_4_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram972_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram972_right : Option (Grid 11) := box17503_4_gram972_rightRows.map Grid.ofRows
private theorem box17503_4_gram972_right_eq : splitChild? row17503Orientation.signs box17503_4_gram972_run0 0 0 1 8 (134340177725078) true = box17503_4_gram972_right := by decide +kernel

private def box17503_4_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram972_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285a943a9819381438182a0918484a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram973_run0 : Option (Grid 11) := box17503_4_gram973_run0Rows.map Grid.ofRows
private theorem box17503_4_gram973_run0_eq : (box17503_4_gram972_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285a943a9819381438182a0918484a1a381a0818031)) = box17503_4_gram973_run0 := by decide +kernel

private def box17503_4_gram973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram973_run0.bind (run row17503Orientation.signs 7 0x312032a921a993a8a285a943a981))).map Grid.toRows)
private def box17503_4_gram973_run8 : Option (Grid 11) := box17503_4_gram973_run8Rows.map Grid.ofRows
private theorem box17503_4_gram973_run8_eq : (box17503_4_gram973_run0.bind (run row17503Orientation.signs 7 0x312032a921a993a8a285a943a981)) = box17503_4_gram973_run8 := by decide +kernel

private theorem box17503_4_gram973_run : box17503_4_gram972_left.bind (run row17503Orientation.signs 15 0x312032a921a993a8a285a943a9819381438182a0918484a1a381a0818031) = box17503_4_gram973_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312032a921a993a8a285a943a9819381438182a0918484a1a381a0818031 box17503_4_gram973_run0_eq (box17503_4_gram973_run8_eq)

def box17503_4_gram973 : Tree 11 := .close 15 0x312032a921a993a8a285a943a9819381438182a0918484a1a381a0818031
private theorem box17503_4_gram973_checked : box17503_4_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram972_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram973_run (by decide +kernel)

private def box17503_4_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram972_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285a943954354a1a9819381438182a053a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram974_run0 : Option (Grid 11) := box17503_4_gram974_run0Rows.map Grid.ofRows
private theorem box17503_4_gram974_run0_eq : (box17503_4_gram972_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285a943954354a1a9819381438182a053a8918484a1a381a0818031)) = box17503_4_gram974_run0 := by decide +kernel

private def box17503_4_gram974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram974_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285a943954354a1a9819381))).map Grid.toRows)
private def box17503_4_gram974_run8 : Option (Grid 11) := box17503_4_gram974_run8Rows.map Grid.ofRows
private theorem box17503_4_gram974_run8_eq : (box17503_4_gram974_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285a943954354a1a9819381)) = box17503_4_gram974_run8 := by decide +kernel

private def box17503_4_gram974_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram974_run8.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_4_gram974_run16 : Option (Grid 11) := box17503_4_gram974_run16Rows.map Grid.ofRows
private theorem box17503_4_gram974_run16_eq : (box17503_4_gram974_run8.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_4_gram974_run16 := by decide +kernel

private theorem box17503_4_gram974_run : box17503_4_gram972_right.bind (run row17503Orientation.signs 19 0x312032a921a993a8a985a285a943954354a1a9819381438182a053a8918484a1a381a0818031) = box17503_4_gram974_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312032a921a993a8a985a285a943954354a1a9819381438182a053a8918484a1a381a0818031 box17503_4_gram974_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a921a993a8a985a285a943954354a1a9819381 box17503_4_gram974_run8_eq (box17503_4_gram974_run16_eq))

def box17503_4_gram974 : Tree 11 := .close 19 0x312032a921a993a8a985a285a943954354a1a9819381438182a053a8918484a1a381a0818031
private theorem box17503_4_gram974_checked : box17503_4_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram972_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram974_run (by decide +kernel)

def box17503_4_gram972 : Tree 11 := .split 4 0xa28582a0a25151a8 1 8 (134340177725078) box17503_4_gram973 box17503_4_gram974
private theorem box17503_4_gram972_checked : box17503_4_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram971_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram972_run box17503_4_gram972_left_eq box17503_4_gram972_right_eq box17503_4_gram973_checked box17503_4_gram974_checked

private def box17503_4_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram971_right.bind (run row17503Orientation.signs 8 0x82a0a28582a054a1a251904153a851a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_4_gram975_run0 : Option (Grid 11) := box17503_4_gram975_run0Rows.map Grid.ofRows
private theorem box17503_4_gram975_run0_eq : (box17503_4_gram971_right.bind (run row17503Orientation.signs 8 0x82a0a28582a054a1a251904153a851a8918484a140a1a381a081)) = box17503_4_gram975_run0 := by decide +kernel

private def box17503_4_gram975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram975_run0.bind (run row17503Orientation.signs 5 0x82a0a28582a054a1a251))).map Grid.toRows)
private def box17503_4_gram975_run8 : Option (Grid 11) := box17503_4_gram975_run8Rows.map Grid.ofRows
private theorem box17503_4_gram975_run8_eq : (box17503_4_gram975_run0.bind (run row17503Orientation.signs 5 0x82a0a28582a054a1a251)) = box17503_4_gram975_run8 := by decide +kernel

private theorem box17503_4_gram975_run : box17503_4_gram971_right.bind (run row17503Orientation.signs 13 0x82a0a28582a054a1a251904153a851a8918484a140a1a381a081) = box17503_4_gram975_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a0a28582a054a1a251904153a851a8918484a140a1a381a081 box17503_4_gram975_run0_eq (box17503_4_gram975_run8_eq)

private def box17503_4_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram975_run8 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram975_left : Option (Grid 11) := box17503_4_gram975_leftRows.map Grid.ofRows
private theorem box17503_4_gram975_left_eq : splitChild? row17503Orientation.signs box17503_4_gram975_run8 0 0 1 8 (134340177725078) false = box17503_4_gram975_left := by decide +kernel

private def box17503_4_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram975_run8 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram975_right : Option (Grid 11) := box17503_4_gram975_rightRows.map Grid.ofRows
private theorem box17503_4_gram975_right_eq : splitChild? row17503Orientation.signs box17503_4_gram975_run8 0 0 1 8 (134340177725078) true = box17503_4_gram975_right := by decide +kernel

private def box17503_4_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram975_left.bind (run row17503Orientation.signs 8 0x80949052408184a050a89285954393814381a0818031))).map Grid.toRows)
private def box17503_4_gram976_run0 : Option (Grid 11) := box17503_4_gram976_run0Rows.map Grid.ofRows
private theorem box17503_4_gram976_run0_eq : (box17503_4_gram975_left.bind (run row17503Orientation.signs 8 0x80949052408184a050a89285954393814381a0818031)) = box17503_4_gram976_run0 := by decide +kernel

private def box17503_4_gram976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram976_run0.bind (run row17503Orientation.signs 3 0x809490524081))).map Grid.toRows)
private def box17503_4_gram976_run8 : Option (Grid 11) := box17503_4_gram976_run8Rows.map Grid.ofRows
private theorem box17503_4_gram976_run8_eq : (box17503_4_gram976_run0.bind (run row17503Orientation.signs 3 0x809490524081)) = box17503_4_gram976_run8 := by decide +kernel

private theorem box17503_4_gram976_run : box17503_4_gram975_left.bind (run row17503Orientation.signs 11 0x80949052408184a050a89285954393814381a0818031) = box17503_4_gram976_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x80949052408184a050a89285954393814381a0818031 box17503_4_gram976_run0_eq (box17503_4_gram976_run8_eq)

def box17503_4_gram976 : Tree 11 := .close 11 0x80949052408184a050a89285954393814381a0818031
private theorem box17503_4_gram976_checked : box17503_4_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram975_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram976_run (by decide +kernel)

private def box17503_4_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram975_right.bind (run row17503Orientation.signs 8 0x409880949052408150a89285954384a193814381))).map Grid.toRows)
private def box17503_4_gram977_run0 : Option (Grid 11) := box17503_4_gram977_run0Rows.map Grid.ofRows
private theorem box17503_4_gram977_run0_eq : (box17503_4_gram975_right.bind (run row17503Orientation.signs 8 0x409880949052408150a89285954384a193814381)) = box17503_4_gram977_run0 := by decide +kernel

private def box17503_4_gram977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram977_run0.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_4_gram977_run8 : Option (Grid 11) := box17503_4_gram977_run8Rows.map Grid.ofRows
private theorem box17503_4_gram977_run8_eq : (box17503_4_gram977_run0.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_4_gram977_run8 := by decide +kernel

private theorem box17503_4_gram977_run : box17503_4_gram975_right.bind (run row17503Orientation.signs 10 0x409880949052408150a89285954384a193814381) = box17503_4_gram977_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x409880949052408150a89285954384a193814381 box17503_4_gram977_run0_eq (box17503_4_gram977_run8_eq)

def box17503_4_gram977 : Tree 11 := .close 10 0x409880949052408150a89285954384a193814381
private theorem box17503_4_gram977_checked : box17503_4_gram977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram975_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram977_run (by decide +kernel)

def box17503_4_gram975 : Tree 11 := .split 13 0x82a0a28582a054a1a251904153a851a8918484a140a1a381a081 1 8 (134340177725078) box17503_4_gram976 box17503_4_gram977
private theorem box17503_4_gram975_checked : box17503_4_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram971_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram975_run box17503_4_gram975_left_eq box17503_4_gram975_right_eq box17503_4_gram976_checked box17503_4_gram977_checked

def box17503_4_gram971 : Tree 11 := .split 2 0x51a4a081 8 10 (-55391853107821) box17503_4_gram972 box17503_4_gram975
private theorem box17503_4_gram971_checked : box17503_4_gram971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram965_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram971_run box17503_4_gram971_left_eq box17503_4_gram971_right_eq box17503_4_gram972_checked box17503_4_gram975_checked

def box17503_4_gram965 : Tree 11 := .split 1 0x8031 1 10 (157919275764189) box17503_4_gram966 box17503_4_gram971
private theorem box17503_4_gram965_checked : box17503_4_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram961_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram965_run box17503_4_gram965_left_eq box17503_4_gram965_right_eq box17503_4_gram966_checked box17503_4_gram971_checked

def box17503_4_gram961 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram962 box17503_4_gram965
private theorem box17503_4_gram961_checked : box17503_4_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram935_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram961_run box17503_4_gram961_left_eq box17503_4_gram961_right_eq box17503_4_gram962_checked box17503_4_gram965_checked

def box17503_4_gram935 : Tree 11 := .split 0 0x0 8 10 (-68207780939867) box17503_4_gram936 box17503_4_gram961
theorem box17503_4_gram935_checked : box17503_4_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram934_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram935_run box17503_4_gram935_left_eq box17503_4_gram935_right_eq box17503_4_gram936_checked box17503_4_gram961_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

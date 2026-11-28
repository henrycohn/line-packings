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
private theorem box17503_14_gram1451_run : box17503_14_gram1450_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1450_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1450_left

private def box17503_14_gram1451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1450_left 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1451_left : Option (Grid 11) := box17503_14_gram1451_leftRows.map Grid.ofRows
private theorem box17503_14_gram1451_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1450_left 0 0 1 10 (114367572421611) false = box17503_14_gram1451_left := by decide +kernel

private def box17503_14_gram1451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1450_left 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1451_right : Option (Grid 11) := box17503_14_gram1451_rightRows.map Grid.ofRows
private theorem box17503_14_gram1451_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1450_left 0 0 1 10 (114367572421611) true = box17503_14_gram1451_right := by decide +kernel

private theorem box17503_14_gram1452_run : box17503_14_gram1451_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1451_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1451_left

private def box17503_14_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1451_left 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram1452_left : Option (Grid 11) := box17503_14_gram1452_leftRows.map Grid.ofRows
private theorem box17503_14_gram1452_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1451_left 0 0 8 10 (-89710961707705) false = box17503_14_gram1452_left := by decide +kernel

private def box17503_14_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1451_left 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram1452_right : Option (Grid 11) := box17503_14_gram1452_rightRows.map Grid.ofRows
private theorem box17503_14_gram1452_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1451_left 0 0 8 10 (-89710961707705) true = box17503_14_gram1452_right := by decide +kernel

private def box17503_14_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1452_left.bind (run row17503Orientation.signs 8 0x87a582a575a1a251a03175a891a851a8a381))).map Grid.toRows)
private def box17503_14_gram1453_run0 : Option (Grid 11) := box17503_14_gram1453_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1453_run0_eq : (box17503_14_gram1452_left.bind (run row17503Orientation.signs 8 0x87a582a575a1a251a03175a891a851a8a381)) = box17503_14_gram1453_run0 := by decide +kernel

private def box17503_14_gram1453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1453_run0.bind (run row17503Orientation.signs 1 0x87a5))).map Grid.toRows)
private def box17503_14_gram1453_run8 : Option (Grid 11) := box17503_14_gram1453_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1453_run8_eq : (box17503_14_gram1453_run0.bind (run row17503Orientation.signs 1 0x87a5)) = box17503_14_gram1453_run8 := by decide +kernel

private theorem box17503_14_gram1453_run : box17503_14_gram1452_left.bind (run row17503Orientation.signs 9 0x87a582a575a1a251a03175a891a851a8a381) = box17503_14_gram1453_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x87a582a575a1a251a03175a891a851a8a381 box17503_14_gram1453_run0_eq (box17503_14_gram1453_run8_eq)

private def box17503_14_gram1453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1453_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1453_left : Option (Grid 11) := box17503_14_gram1453_leftRows.map Grid.ofRows
private theorem box17503_14_gram1453_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1453_run8 0 0 1 8 (164730420639040) false = box17503_14_gram1453_left := by decide +kernel

private def box17503_14_gram1453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1453_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1453_right : Option (Grid 11) := box17503_14_gram1453_rightRows.map Grid.ofRows
private theorem box17503_14_gram1453_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1453_run8 0 0 1 8 (164730420639040) true = box17503_14_gram1453_right := by decide +kernel

private def box17503_14_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1453_left.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409890a2905292a121a0a28582a0a980a2859084954354a143814081903182a053a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_14_gram1454_run0 : Option (Grid 11) := box17503_14_gram1454_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1454_run0_eq : (box17503_14_gram1453_left.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409890a2905292a121a0a28582a0a980a2859084954354a143814081903182a053a851a850a89384918484a14381a0818031)) = box17503_14_gram1454_run0 := by decide +kernel

private def box17503_14_gram1454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1454_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409890a2905292a121a0a28582a0a980a2859084954354a143814081903182a053a8))).map Grid.toRows)
private def box17503_14_gram1454_run8 : Option (Grid 11) := box17503_14_gram1454_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1454_run8_eq : (box17503_14_gram1454_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409890a2905292a121a0a28582a0a980a2859084954354a143814081903182a053a8)) = box17503_14_gram1454_run8 := by decide +kernel

private def box17503_14_gram1454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1454_run8.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409890a2905292a121a0a28582a0a980a285))).map Grid.toRows)
private def box17503_14_gram1454_run16 : Option (Grid 11) := box17503_14_gram1454_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1454_run16_eq : (box17503_14_gram1454_run8.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409890a2905292a121a0a28582a0a980a285)) = box17503_14_gram1454_run16 := by decide +kernel

private def box17503_14_gram1454_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1454_run16.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a98091804098))).map Grid.toRows)
private def box17503_14_gram1454_run24 : Option (Grid 11) := box17503_14_gram1454_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1454_run24_eq : (box17503_14_gram1454_run16.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a98091804098)) = box17503_14_gram1454_run24 := by decide +kernel

private theorem box17503_14_gram1454_run : box17503_14_gram1453_left.bind (run row17503Orientation.signs 32 0xa09292a190a1a941a041a9809180409890a2905292a121a0a28582a0a980a2859084954354a143814081903182a053a851a850a89384918484a14381a0818031) = box17503_14_gram1454_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa09292a190a1a941a041a9809180409890a2905292a121a0a28582a0a980a2859084954354a143814081903182a053a851a850a89384918484a14381a0818031 box17503_14_gram1454_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa09292a190a1a941a041a9809180409890a2905292a121a0a28582a0a980a2859084954354a143814081903182a053a8 box17503_14_gram1454_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa09292a190a1a941a041a9809180409890a2905292a121a0a28582a0a980a285 box17503_14_gram1454_run16_eq (box17503_14_gram1454_run24_eq)))

def box17503_14_gram1454 : Tree 11 := .close 32 0xa09292a190a1a941a041a9809180409890a2905292a121a0a28582a0a980a2859084954354a143814081903182a053a851a850a89384918484a14381a0818031
private theorem box17503_14_gram1454_checked : box17503_14_gram1454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1453_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1454_run (by decide +kernel)

private def box17503_14_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1453_right.bind (run row17503Orientation.signs 8 0xa285425182a0a28582a054a190a1a251a941903191a851a89381a0818031))).map Grid.toRows)
private def box17503_14_gram1455_run0 : Option (Grid 11) := box17503_14_gram1455_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1455_run0_eq : (box17503_14_gram1453_right.bind (run row17503Orientation.signs 8 0xa285425182a0a28582a054a190a1a251a941903191a851a89381a0818031)) = box17503_14_gram1455_run0 := by decide +kernel

private def box17503_14_gram1455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1455_run0.bind (run row17503Orientation.signs 7 0xa285425182a0a28582a054a190a1))).map Grid.toRows)
private def box17503_14_gram1455_run8 : Option (Grid 11) := box17503_14_gram1455_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1455_run8_eq : (box17503_14_gram1455_run0.bind (run row17503Orientation.signs 7 0xa285425182a0a28582a054a190a1)) = box17503_14_gram1455_run8 := by decide +kernel

private theorem box17503_14_gram1455_run : box17503_14_gram1453_right.bind (run row17503Orientation.signs 15 0xa285425182a0a28582a054a190a1a251a941903191a851a89381a0818031) = box17503_14_gram1455_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa285425182a0a28582a054a190a1a251a941903191a851a89381a0818031 box17503_14_gram1455_run0_eq (box17503_14_gram1455_run8_eq)

private def box17503_14_gram1455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1455_run8 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1455_left : Option (Grid 11) := box17503_14_gram1455_leftRows.map Grid.ofRows
private theorem box17503_14_gram1455_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1455_run8 0 0 1 10 (108203419743134) false = box17503_14_gram1455_left := by decide +kernel

private def box17503_14_gram1455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1455_run8 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1455_right : Option (Grid 11) := box17503_14_gram1455_rightRows.map Grid.ofRows
private theorem box17503_14_gram1455_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1455_run8 0 0 1 10 (108203419743134) true = box17503_14_gram1455_right := by decide +kernel

private def box17503_14_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1455_left.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251a94182a021a051a8918487a175a184a1a081))).map Grid.toRows)
private def box17503_14_gram1456_run0 : Option (Grid 11) := box17503_14_gram1456_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1456_run0_eq : (box17503_14_gram1455_left.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251a94182a021a051a8918487a175a184a1a081)) = box17503_14_gram1456_run0 := by decide +kernel

private def box17503_14_gram1456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1456_run0.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251a941))).map Grid.toRows)
private def box17503_14_gram1456_run8 : Option (Grid 11) := box17503_14_gram1456_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1456_run8_eq : (box17503_14_gram1456_run0.bind (run row17503Orientation.signs 8 0x429882a772969276a28597a192a142a1a2517251a941)) = box17503_14_gram1456_run8 := by decide +kernel

private def box17503_14_gram1456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1456_run8.bind (run row17503Orientation.signs 3 0x429882a77296))).map Grid.toRows)
private def box17503_14_gram1456_run16 : Option (Grid 11) := box17503_14_gram1456_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1456_run16_eq : (box17503_14_gram1456_run8.bind (run row17503Orientation.signs 3 0x429882a77296)) = box17503_14_gram1456_run16 := by decide +kernel

private theorem box17503_14_gram1456_run : box17503_14_gram1455_left.bind (run row17503Orientation.signs 19 0x429882a772969276a28597a192a142a1a2517251a94182a021a051a8918487a175a184a1a081) = box17503_14_gram1456_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x429882a772969276a28597a192a142a1a2517251a94182a021a051a8918487a175a184a1a081 box17503_14_gram1456_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a772969276a28597a192a142a1a2517251a941 box17503_14_gram1456_run8_eq (box17503_14_gram1456_run16_eq))

def box17503_14_gram1456 : Tree 11 := .close 19 0x429882a772969276a28597a192a142a1a2517251a94182a021a051a8918487a175a184a1a081
private theorem box17503_14_gram1456_checked : box17503_14_gram1456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1455_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1456_run (by decide +kernel)

private def box17503_14_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1455_right.bind (run row17503Orientation.signs 8 0x4098809490a2a94191809276905297a192a121a09276a285a943954397a1938143817251a941502182a021a053a891a851a850a89184908475a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1457_run0 : Option (Grid 11) := box17503_14_gram1457_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1457_run0_eq : (box17503_14_gram1455_right.bind (run row17503Orientation.signs 8 0x4098809490a2a94191809276905297a192a121a09276a285a943954397a1938143817251a941502182a021a053a891a851a850a89184908475a184a140a1a381a081)) = box17503_14_gram1457_run0 := by decide +kernel

private def box17503_14_gram1457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1457_run0.bind (run row17503Orientation.signs 8 0x4098809490a2a94191809276905297a192a121a09276a285a943954397a1938143817251a941502182a021a053a891a851a8))).map Grid.toRows)
private def box17503_14_gram1457_run8 : Option (Grid 11) := box17503_14_gram1457_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1457_run8_eq : (box17503_14_gram1457_run0.bind (run row17503Orientation.signs 8 0x4098809490a2a94191809276905297a192a121a09276a285a943954397a1938143817251a941502182a021a053a891a851a8)) = box17503_14_gram1457_run8 := by decide +kernel

private def box17503_14_gram1457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1457_run8.bind (run row17503Orientation.signs 8 0x4098809490a2a94191809276905297a192a121a09276a285a943954397a193814381))).map Grid.toRows)
private def box17503_14_gram1457_run16 : Option (Grid 11) := box17503_14_gram1457_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1457_run16_eq : (box17503_14_gram1457_run8.bind (run row17503Orientation.signs 8 0x4098809490a2a94191809276905297a192a121a09276a285a943954397a193814381)) = box17503_14_gram1457_run16 := by decide +kernel

private def box17503_14_gram1457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1457_run16.bind (run row17503Orientation.signs 8 0x4098809490a2a94191809276905297a192a1))).map Grid.toRows)
private def box17503_14_gram1457_run24 : Option (Grid 11) := box17503_14_gram1457_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1457_run24_eq : (box17503_14_gram1457_run16.bind (run row17503Orientation.signs 8 0x4098809490a2a94191809276905297a192a1)) = box17503_14_gram1457_run24 := by decide +kernel

private def box17503_14_gram1457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1457_run24.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_14_gram1457_run32 : Option (Grid 11) := box17503_14_gram1457_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1457_run32_eq : (box17503_14_gram1457_run24.bind (run row17503Orientation.signs 1 0x4098)) = box17503_14_gram1457_run32 := by decide +kernel

private theorem box17503_14_gram1457_run : box17503_14_gram1455_right.bind (run row17503Orientation.signs 33 0x4098809490a2a94191809276905297a192a121a09276a285a943954397a1938143817251a941502182a021a053a891a851a850a89184908475a184a140a1a381a081) = box17503_14_gram1457_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x4098809490a2a94191809276905297a192a121a09276a285a943954397a1938143817251a941502182a021a053a891a851a850a89184908475a184a140a1a381a081 box17503_14_gram1457_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x4098809490a2a94191809276905297a192a121a09276a285a943954397a1938143817251a941502182a021a053a891a851a8 box17503_14_gram1457_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x4098809490a2a94191809276905297a192a121a09276a285a943954397a193814381 box17503_14_gram1457_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x4098809490a2a94191809276905297a192a1 box17503_14_gram1457_run24_eq (box17503_14_gram1457_run32_eq))))

def box17503_14_gram1457 : Tree 11 := .close 33 0x4098809490a2a94191809276905297a192a121a09276a285a943954397a1938143817251a941502182a021a053a891a851a850a89184908475a184a140a1a381a081
private theorem box17503_14_gram1457_checked : box17503_14_gram1457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1455_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1457_run (by decide +kernel)

def box17503_14_gram1455 : Tree 11 := .split 15 0xa285425182a0a28582a054a190a1a251a941903191a851a89381a0818031 1 10 (108203419743134) box17503_14_gram1456 box17503_14_gram1457
private theorem box17503_14_gram1455_checked : box17503_14_gram1455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1453_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1455_run box17503_14_gram1455_left_eq box17503_14_gram1455_right_eq box17503_14_gram1456_checked box17503_14_gram1457_checked

def box17503_14_gram1453 : Tree 11 := .split 9 0x87a582a575a1a251a03175a891a851a8a381 1 8 (164730420639040) box17503_14_gram1454 box17503_14_gram1455
private theorem box17503_14_gram1453_checked : box17503_14_gram1453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1452_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1453_run box17503_14_gram1453_left_eq box17503_14_gram1453_right_eq box17503_14_gram1454_checked box17503_14_gram1455_checked

private def box17503_14_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1452_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_14_gram1458_run0 : Option (Grid 11) := box17503_14_gram1458_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1458_run0_eq : (box17503_14_gram1452_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_14_gram1458_run0 := by decide +kernel

private theorem box17503_14_gram1458_run : box17503_14_gram1452_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_14_gram1458_run0 :=
  box17503_14_gram1458_run0_eq

private def box17503_14_gram1458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1458_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1458_left : Option (Grid 11) := box17503_14_gram1458_leftRows.map Grid.ofRows
private theorem box17503_14_gram1458_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1458_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1458_left := by decide +kernel

private def box17503_14_gram1458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1458_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1458_right : Option (Grid 11) := box17503_14_gram1458_rightRows.map Grid.ofRows
private theorem box17503_14_gram1458_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1458_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1458_right := by decide +kernel

private def box17503_14_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1458_left.bind (run row17503Orientation.signs 8 0xa09292a19081a941a04191804098a28591a2905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1459_run0 : Option (Grid 11) := box17503_14_gram1459_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1459_run0_eq : (box17503_14_gram1458_left.bind (run row17503Orientation.signs 8 0xa09292a19081a941a04191804098a28591a2905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031)) = box17503_14_gram1459_run0 := by decide +kernel

private def box17503_14_gram1459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1459_run0.bind (run row17503Orientation.signs 8 0xa09292a19081a941a04191804098a28591a2905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a8))).map Grid.toRows)
private def box17503_14_gram1459_run8 : Option (Grid 11) := box17503_14_gram1459_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1459_run8_eq : (box17503_14_gram1459_run0.bind (run row17503Orientation.signs 8 0xa09292a19081a941a04191804098a28591a2905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a8)) = box17503_14_gram1459_run8 := by decide +kernel

private def box17503_14_gram1459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1459_run8.bind (run row17503Orientation.signs 8 0xa09292a19081a941a04191804098a28591a2905292a182a021a0a28582a0a28590849543))).map Grid.toRows)
private def box17503_14_gram1459_run16 : Option (Grid 11) := box17503_14_gram1459_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1459_run16_eq : (box17503_14_gram1459_run8.bind (run row17503Orientation.signs 8 0xa09292a19081a941a04191804098a28591a2905292a182a021a0a28582a0a28590849543)) = box17503_14_gram1459_run16 := by decide +kernel

private def box17503_14_gram1459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1459_run16.bind (run row17503Orientation.signs 8 0xa09292a19081a941a04191804098a28591a29052))).map Grid.toRows)
private def box17503_14_gram1459_run24 : Option (Grid 11) := box17503_14_gram1459_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1459_run24_eq : (box17503_14_gram1459_run16.bind (run row17503Orientation.signs 8 0xa09292a19081a941a04191804098a28591a29052)) = box17503_14_gram1459_run24 := by decide +kernel

private def box17503_14_gram1459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1459_run24.bind (run row17503Orientation.signs 2 0xa09292a1))).map Grid.toRows)
private def box17503_14_gram1459_run32 : Option (Grid 11) := box17503_14_gram1459_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1459_run32_eq : (box17503_14_gram1459_run24.bind (run row17503Orientation.signs 2 0xa09292a1)) = box17503_14_gram1459_run32 := by decide +kernel

private theorem box17503_14_gram1459_run : box17503_14_gram1458_left.bind (run row17503Orientation.signs 34 0xa09292a19081a941a04191804098a28591a2905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031) = box17503_14_gram1459_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa09292a19081a941a04191804098a28591a2905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031 box17503_14_gram1459_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa09292a19081a941a04191804098a28591a2905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a8 box17503_14_gram1459_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa09292a19081a941a04191804098a28591a2905292a182a021a0a28582a0a28590849543 box17503_14_gram1459_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa09292a19081a941a04191804098a28591a29052 box17503_14_gram1459_run24_eq (box17503_14_gram1459_run32_eq))))

def box17503_14_gram1459 : Tree 11 := .close 34 0xa09292a19081a941a04191804098a28591a2905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_14_gram1459_checked : box17503_14_gram1459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1458_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1459_run (by decide +kernel)

private def box17503_14_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1458_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a091a851a8918484a1a0818031))).map Grid.toRows)
private def box17503_14_gram1460_run0 : Option (Grid 11) := box17503_14_gram1460_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1460_run0_eq : (box17503_14_gram1458_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a28582a091a851a8918484a1a0818031)) = box17503_14_gram1460_run0 := by decide +kernel

private def box17503_14_gram1460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1460_run0.bind (run row17503Orientation.signs 3 0x21a0a28582a0))).map Grid.toRows)
private def box17503_14_gram1460_run8 : Option (Grid 11) := box17503_14_gram1460_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1460_run8_eq : (box17503_14_gram1460_run0.bind (run row17503Orientation.signs 3 0x21a0a28582a0)) = box17503_14_gram1460_run8 := by decide +kernel

private theorem box17503_14_gram1460_run : box17503_14_gram1458_right.bind (run row17503Orientation.signs 11 0x21a0a28582a0a28582a091a851a8918484a1a0818031) = box17503_14_gram1460_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a0a28582a0a28582a091a851a8918484a1a0818031 box17503_14_gram1460_run0_eq (box17503_14_gram1460_run8_eq)

private def box17503_14_gram1460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1460_run8 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1460_left : Option (Grid 11) := box17503_14_gram1460_leftRows.map Grid.ofRows
private theorem box17503_14_gram1460_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1460_run8 0 0 1 10 (108203419743134) false = box17503_14_gram1460_left := by decide +kernel

private def box17503_14_gram1460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1460_run8 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1460_right : Option (Grid 11) := box17503_14_gram1460_rightRows.map Grid.ofRows
private theorem box17503_14_gram1460_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1460_run8 0 0 1 10 (108203419743134) true = box17503_14_gram1460_right := by decide +kernel

private def box17503_14_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1460_left.bind (run row17503Orientation.signs 8 0x927697a192a1a9817251918475a184a1))).map Grid.toRows)
private def box17503_14_gram1461_run0 : Option (Grid 11) := box17503_14_gram1461_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1461_run0_eq : (box17503_14_gram1460_left.bind (run row17503Orientation.signs 8 0x927697a192a1a9817251918475a184a1)) = box17503_14_gram1461_run0 := by decide +kernel

private theorem box17503_14_gram1461_run : box17503_14_gram1460_left.bind (run row17503Orientation.signs 8 0x927697a192a1a9817251918475a184a1) = box17503_14_gram1461_run0 :=
  box17503_14_gram1461_run0_eq

def box17503_14_gram1461 : Tree 11 := .close 8 0x927697a192a1a9817251918475a184a1
private theorem box17503_14_gram1461_checked : box17503_14_gram1461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1460_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1461_run (by decide +kernel)

private def box17503_14_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1460_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a981725182a021a091a851a87296918475a184a192a1a981a081))).map Grid.toRows)
private def box17503_14_gram1462_run0 : Option (Grid 11) := box17503_14_gram1462_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1462_run0_eq : (box17503_14_gram1460_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a981725182a021a091a851a87296918475a184a192a1a981a081)) = box17503_14_gram1462_run0 := by decide +kernel

private def box17503_14_gram1462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1462_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a981725182a021a091a8))).map Grid.toRows)
private def box17503_14_gram1462_run8 : Option (Grid 11) := box17503_14_gram1462_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1462_run8_eq : (box17503_14_gram1462_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a981725182a021a091a8)) = box17503_14_gram1462_run8 := by decide +kernel

private def box17503_14_gram1462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1462_run8.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_14_gram1462_run16 : Option (Grid 11) := box17503_14_gram1462_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1462_run16_eq : (box17503_14_gram1462_run8.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_14_gram1462_run16 := by decide +kernel

private theorem box17503_14_gram1462_run : box17503_14_gram1460_right.bind (run row17503Orientation.signs 21 0x21a7219772969276a285976297a192a1a981725182a021a091a851a87296918475a184a192a1a981a081) = box17503_14_gram1462_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285976297a192a1a981725182a021a091a851a87296918475a184a192a1a981a081 box17503_14_gram1462_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285976297a192a1a981725182a021a091a8 box17503_14_gram1462_run8_eq (box17503_14_gram1462_run16_eq))

def box17503_14_gram1462 : Tree 11 := .close 21 0x21a7219772969276a285976297a192a1a981725182a021a091a851a87296918475a184a192a1a981a081
private theorem box17503_14_gram1462_checked : box17503_14_gram1462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1460_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1462_run (by decide +kernel)

def box17503_14_gram1460 : Tree 11 := .split 11 0x21a0a28582a0a28582a091a851a8918484a1a0818031 1 10 (108203419743134) box17503_14_gram1461 box17503_14_gram1462
private theorem box17503_14_gram1460_checked : box17503_14_gram1460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1458_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1460_run box17503_14_gram1460_left_eq box17503_14_gram1460_right_eq box17503_14_gram1461_checked box17503_14_gram1462_checked

def box17503_14_gram1458 : Tree 11 := .split 2 0xa25151a8 1 8 (164730420639040) box17503_14_gram1459 box17503_14_gram1460
private theorem box17503_14_gram1458_checked : box17503_14_gram1458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1452_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1458_run box17503_14_gram1458_left_eq box17503_14_gram1458_right_eq box17503_14_gram1459_checked box17503_14_gram1460_checked

def box17503_14_gram1452 : Tree 11 := .split 0 0x0 8 10 (-89710961707705) box17503_14_gram1453 box17503_14_gram1458
private theorem box17503_14_gram1452_checked : box17503_14_gram1452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1451_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1452_run box17503_14_gram1452_left_eq box17503_14_gram1452_right_eq box17503_14_gram1453_checked box17503_14_gram1458_checked

private def box17503_14_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1451_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_14_gram1463_run0 : Option (Grid 11) := box17503_14_gram1463_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1463_run0_eq : (box17503_14_gram1451_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_14_gram1463_run0 := by decide +kernel

private theorem box17503_14_gram1463_run : box17503_14_gram1451_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_14_gram1463_run0 :=
  box17503_14_gram1463_run0_eq

private def box17503_14_gram1463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1463_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram1463_left : Option (Grid 11) := box17503_14_gram1463_leftRows.map Grid.ofRows
private theorem box17503_14_gram1463_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1463_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1463_left := by decide +kernel

private def box17503_14_gram1463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1463_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram1463_right : Option (Grid 11) := box17503_14_gram1463_rightRows.map Grid.ofRows
private theorem box17503_14_gram1463_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1463_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1463_right := by decide +kernel

private def box17503_14_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1463_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_14_gram1464_run0 : Option (Grid 11) := box17503_14_gram1464_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1464_run0_eq : (box17503_14_gram1463_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_14_gram1464_run0 := by decide +kernel

private theorem box17503_14_gram1464_run : box17503_14_gram1463_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_14_gram1464_run0 :=
  box17503_14_gram1464_run0_eq

private def box17503_14_gram1464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1464_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1464_left : Option (Grid 11) := box17503_14_gram1464_leftRows.map Grid.ofRows
private theorem box17503_14_gram1464_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1464_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1464_left := by decide +kernel

private def box17503_14_gram1464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1464_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1464_right : Option (Grid 11) := box17503_14_gram1464_rightRows.map Grid.ofRows
private theorem box17503_14_gram1464_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1464_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1464_right := by decide +kernel

private def box17503_14_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1464_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a943954354a193814381a25153a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1465_run0 : Option (Grid 11) := box17503_14_gram1465_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1465_run0_eq : (box17503_14_gram1464_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a943954354a193814381a25153a851a850a8918484a1a381a0818031)) = box17503_14_gram1465_run0 := by decide +kernel

private def box17503_14_gram1465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1465_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a943954354a193814381a251))).map Grid.toRows)
private def box17503_14_gram1465_run8 : Option (Grid 11) := box17503_14_gram1465_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1465_run8_eq : (box17503_14_gram1465_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a943954354a193814381a251)) = box17503_14_gram1465_run8 := by decide +kernel

private def box17503_14_gram1465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1465_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_14_gram1465_run16 : Option (Grid 11) := box17503_14_gram1465_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1465_run16_eq : (box17503_14_gram1465_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_14_gram1465_run16 := by decide +kernel

private theorem box17503_14_gram1465_run : box17503_14_gram1464_left.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a943954354a193814381a25153a851a850a8918484a1a381a0818031) = box17503_14_gram1465_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a943954354a193814381a25153a851a850a8918484a1a381a0818031 box17503_14_gram1465_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a943954354a193814381a251 box17503_14_gram1465_run8_eq (box17503_14_gram1465_run16_eq))

private def box17503_14_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1465_run16 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1465_left : Option (Grid 11) := box17503_14_gram1465_leftRows.map Grid.ofRows
private theorem box17503_14_gram1465_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1465_run16 0 0 1 10 (120531725100087) false = box17503_14_gram1465_left := by decide +kernel

private def box17503_14_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1465_run16 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1465_right : Option (Grid 11) := box17503_14_gram1465_rightRows.map Grid.ofRows
private theorem box17503_14_gram1465_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1465_run16 0 0 1 10 (120531725100087) true = box17503_14_gram1465_right := by decide +kernel

private def box17503_14_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1465_left.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285a94391a290a2905297a154a192a1938143817251a941a32182a021a09180321051a850a891849084905275a184a192a140a1a381a08121a0))).map Grid.toRows)
private def box17503_14_gram1466_run0 : Option (Grid 11) := box17503_14_gram1466_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1466_run0_eq : (box17503_14_gram1465_left.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285a94391a290a2905297a154a192a1938143817251a941a32182a021a09180321051a850a891849084905275a184a192a140a1a381a08121a0)) = box17503_14_gram1466_run0 := by decide +kernel

private def box17503_14_gram1466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1466_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285a94391a290a2905297a154a192a1938143817251a941a32182a021a09180321051a850a891849084))).map Grid.toRows)
private def box17503_14_gram1466_run8 : Option (Grid 11) := box17503_14_gram1466_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1466_run8_eq : (box17503_14_gram1466_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285a94391a290a2905297a154a192a1938143817251a941a32182a021a09180321051a850a891849084)) = box17503_14_gram1466_run8 := by decide +kernel

private def box17503_14_gram1466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1466_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285a94391a290a2905297a154a192a1938143817251a941a321))).map Grid.toRows)
private def box17503_14_gram1466_run16 : Option (Grid 11) := box17503_14_gram1466_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1466_run16_eq : (box17503_14_gram1466_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285a94391a290a2905297a154a192a1938143817251a941a321)) = box17503_14_gram1466_run16 := by decide +kernel

private def box17503_14_gram1466_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1466_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285a94391a290a29052))).map Grid.toRows)
private def box17503_14_gram1466_run24 : Option (Grid 11) := box17503_14_gram1466_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1466_run24_eq : (box17503_14_gram1466_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285a94391a290a29052)) = box17503_14_gram1466_run24 := by decide +kernel

private def box17503_14_gram1466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1466_run24.bind (run row17503Orientation.signs 2 0x54204210))).map Grid.toRows)
private def box17503_14_gram1466_run32 : Option (Grid 11) := box17503_14_gram1466_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1466_run32_eq : (box17503_14_gram1466_run24.bind (run row17503Orientation.signs 2 0x54204210)) = box17503_14_gram1466_run32 := by decide +kernel

private theorem box17503_14_gram1466_run : box17503_14_gram1465_left.bind (run row17503Orientation.signs 34 0x5420421021a940989276a285a94391a290a2905297a154a192a1938143817251a941a32182a021a09180321051a850a891849084905275a184a192a140a1a381a08121a0) = box17503_14_gram1466_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x5420421021a940989276a285a94391a290a2905297a154a192a1938143817251a941a32182a021a09180321051a850a891849084905275a184a192a140a1a381a08121a0 box17503_14_gram1466_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x5420421021a940989276a285a94391a290a2905297a154a192a1938143817251a941a32182a021a09180321051a850a891849084 box17503_14_gram1466_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x5420421021a940989276a285a94391a290a2905297a154a192a1938143817251a941a321 box17503_14_gram1466_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x5420421021a940989276a285a94391a290a29052 box17503_14_gram1466_run24_eq (box17503_14_gram1466_run32_eq))))

def box17503_14_gram1466 : Tree 11 := .close 34 0x5420421021a940989276a285a94391a290a2905297a154a192a1938143817251a941a32182a021a09180321051a850a891849084905275a184a192a140a1a381a08121a0
private theorem box17503_14_gram1466_checked : box17503_14_gram1466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1465_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1466_run (by decide +kernel)

private def box17503_14_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1465_right.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180409890a2905292a121a091849084a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1467_run0 : Option (Grid 11) := box17503_14_gram1467_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1467_run0_eq : (box17503_14_gram1465_right.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180409890a2905292a121a091849084a94384a140a1a381a081)) = box17503_14_gram1467_run0 := by decide +kernel

private def box17503_14_gram1467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1467_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180409890a2905292a1))).map Grid.toRows)
private def box17503_14_gram1467_run8 : Option (Grid 11) := box17503_14_gram1467_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1467_run8_eq : (box17503_14_gram1467_run0.bind (run row17503Orientation.signs 8 0x90a290a1a941a041a9809180409890a2905292a1)) = box17503_14_gram1467_run8 := by decide +kernel

private def box17503_14_gram1467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1467_run8.bind (run row17503Orientation.signs 2 0x90a290a1))).map Grid.toRows)
private def box17503_14_gram1467_run16 : Option (Grid 11) := box17503_14_gram1467_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1467_run16_eq : (box17503_14_gram1467_run8.bind (run row17503Orientation.signs 2 0x90a290a1)) = box17503_14_gram1467_run16 := by decide +kernel

private theorem box17503_14_gram1467_run : box17503_14_gram1465_right.bind (run row17503Orientation.signs 18 0x90a290a1a941a041a9809180409890a2905292a121a091849084a94384a140a1a381a081) = box17503_14_gram1467_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90a290a1a941a041a9809180409890a2905292a121a091849084a94384a140a1a381a081 box17503_14_gram1467_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90a290a1a941a041a9809180409890a2905292a1 box17503_14_gram1467_run8_eq (box17503_14_gram1467_run16_eq))

def box17503_14_gram1467 : Tree 11 := .close 18 0x90a290a1a941a041a9809180409890a2905292a121a091849084a94384a140a1a381a081
private theorem box17503_14_gram1467_checked : box17503_14_gram1467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1465_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1467_run (by decide +kernel)

def box17503_14_gram1465 : Tree 11 := .split 18 0xa28582a0a28582a0a943954354a193814381a25153a851a850a8918484a1a381a0818031 1 10 (120531725100087) box17503_14_gram1466 box17503_14_gram1467
private theorem box17503_14_gram1465_checked : box17503_14_gram1465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1464_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1465_run box17503_14_gram1465_left_eq box17503_14_gram1465_right_eq box17503_14_gram1466_checked box17503_14_gram1467_checked

private def box17503_14_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1464_right.bind (run row17503Orientation.signs 8 0x745375a154a19381438175a853a851a8a08384a1a3818031))).map Grid.toRows)
private def box17503_14_gram1468_run0 : Option (Grid 11) := box17503_14_gram1468_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1468_run0_eq : (box17503_14_gram1464_right.bind (run row17503Orientation.signs 8 0x745375a154a19381438175a853a851a8a08384a1a3818031)) = box17503_14_gram1468_run0 := by decide +kernel

private def box17503_14_gram1468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1468_run0.bind (run row17503Orientation.signs 4 0x745375a154a19381))).map Grid.toRows)
private def box17503_14_gram1468_run8 : Option (Grid 11) := box17503_14_gram1468_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1468_run8_eq : (box17503_14_gram1468_run0.bind (run row17503Orientation.signs 4 0x745375a154a19381)) = box17503_14_gram1468_run8 := by decide +kernel

private theorem box17503_14_gram1468_run : box17503_14_gram1464_right.bind (run row17503Orientation.signs 12 0x745375a154a19381438175a853a851a8a08384a1a3818031) = box17503_14_gram1468_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x745375a154a19381438175a853a851a8a08384a1a3818031 box17503_14_gram1468_run0_eq (box17503_14_gram1468_run8_eq)

private def box17503_14_gram1468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1468_run8 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1468_left : Option (Grid 11) := box17503_14_gram1468_leftRows.map Grid.ofRows
private theorem box17503_14_gram1468_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1468_run8 0 0 1 10 (120531725100087) false = box17503_14_gram1468_left := by decide +kernel

private def box17503_14_gram1468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1468_run8 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1468_right : Option (Grid 11) := box17503_14_gram1468_rightRows.map Grid.ofRows
private theorem box17503_14_gram1468_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1468_run8 0 0 1 10 (120531725100087) true = box17503_14_gram1468_right := by decide +kernel

private def box17503_14_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1468_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a04381a25121a051a887a3954384a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram1469_run0 : Option (Grid 11) := box17503_14_gram1469_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1469_run0_eq : (box17503_14_gram1468_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a04381a25121a051a887a3954384a1a381a081a251)) = box17503_14_gram1469_run0 := by decide +kernel

private def box17503_14_gram1469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1469_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a04381a251))).map Grid.toRows)
private def box17503_14_gram1469_run8 : Option (Grid 11) := box17503_14_gram1469_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1469_run8_eq : (box17503_14_gram1469_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a04381a251)) = box17503_14_gram1469_run8 := by decide +kernel

private theorem box17503_14_gram1469_run : box17503_14_gram1468_left.bind (run row17503Orientation.signs 14 0xa25121a0a25121a04381a25121a051a887a3954384a1a381a081a251) = box17503_14_gram1469_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121a0a25121a04381a25121a051a887a3954384a1a381a081a251 box17503_14_gram1469_run0_eq (box17503_14_gram1469_run8_eq)

private def box17503_14_gram1469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1469_run8 0 0 8 10 (-95875114386182) false).map Grid.toRows)
private def box17503_14_gram1469_left : Option (Grid 11) := box17503_14_gram1469_leftRows.map Grid.ofRows
private theorem box17503_14_gram1469_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1469_run8 0 0 8 10 (-95875114386182) false = box17503_14_gram1469_left := by decide +kernel

private def box17503_14_gram1469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1469_run8 0 0 8 10 (-95875114386182) true).map Grid.toRows)
private def box17503_14_gram1469_right : Option (Grid 11) := box17503_14_gram1469_rightRows.map Grid.ofRows
private theorem box17503_14_gram1469_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1469_run8 0 0 8 10 (-95875114386182) true = box17503_14_gram1469_right := by decide +kernel

private def box17503_14_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1469_left.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251502121a093a870a87183a94387a175a193814381a25121a053a891a851a850a891849084718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1470_run0 : Option (Grid 11) := box17503_14_gram1470_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1470_run0_eq : (box17503_14_gram1469_left.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251502121a093a870a87183a94387a175a193814381a25121a053a891a851a850a891849084718387a184a140a1a381a081)) = box17503_14_gram1470_run0 := by decide +kernel

private def box17503_14_gram1470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1470_run0.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251502121a093a870a87183a94387a175a193814381a25121a053a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram1470_run8 : Option (Grid 11) := box17503_14_gram1470_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1470_run8_eq : (box17503_14_gram1470_run0.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251502121a093a870a87183a94387a175a193814381a25121a053a891a851a850a8)) = box17503_14_gram1470_run8 := by decide +kernel

private def box17503_14_gram1470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1470_run8.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251502121a093a870a87183a94387a175a1))).map Grid.toRows)
private def box17503_14_gram1470_run16 : Option (Grid 11) := box17503_14_gram1470_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1470_run16_eq : (box17503_14_gram1470_run8.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251502121a093a870a87183a94387a175a1)) = box17503_14_gram1470_run16 := by decide +kernel

private def box17503_14_gram1470_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1470_run16.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251))).map Grid.toRows)
private def box17503_14_gram1470_run24 : Option (Grid 11) := box17503_14_gram1470_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1470_run24_eq : (box17503_14_gram1470_run16.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251)) = box17503_14_gram1470_run24 := by decide +kernel

private def box17503_14_gram1470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1470_run24.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943))).map Grid.toRows)
private def box17503_14_gram1470_run32 : Option (Grid 11) := box17503_14_gram1470_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1470_run32_eq : (box17503_14_gram1470_run24.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943)) = box17503_14_gram1470_run32 := by decide +kernel

private def box17503_14_gram1470_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1470_run32.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a1a271a2517251a94191802130))).map Grid.toRows)
private def box17503_14_gram1470_run40 : Option (Grid 11) := box17503_14_gram1470_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1470_run40_eq : (box17503_14_gram1470_run32.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a1a271a2517251a94191802130)) = box17503_14_gram1470_run40 := by decide +kernel

private def box17503_14_gram1470_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1470_run40.bind (run row17503Orientation.signs 5 0x907390a2a09270929762))).map Grid.toRows)
private def box17503_14_gram1470_run48 : Option (Grid 11) := box17503_14_gram1470_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1470_run48_eq : (box17503_14_gram1470_run40.bind (run row17503Orientation.signs 5 0x907390a2a09270929762)) = box17503_14_gram1470_run48 := by decide +kernel

private theorem box17503_14_gram1470_run : box17503_14_gram1469_left.bind (run row17503Orientation.signs 53 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251502121a093a870a87183a94387a175a193814381a25121a053a891a851a850a891849084718387a184a140a1a381a081) = box17503_14_gram1470_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251502121a093a870a87183a94387a175a193814381a25121a053a891a851a850a891849084718387a184a140a1a381a081 box17503_14_gram1470_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251502121a093a870a87183a94387a175a193814381a25121a053a891a851a850a8 box17503_14_gram1470_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251502121a093a870a87183a94387a175a1 box17503_14_gram1470_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251 box17503_14_gram1470_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943 box17503_14_gram1470_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x907390a2a0927092976297a192a1a271a2517251a94191802130 box17503_14_gram1470_run40_eq (box17503_14_gram1470_run48_eq))))))

def box17503_14_gram1470 : Tree 11 := .close 53 0x907390a2a0927092976297a192a1a271a2517251a94191802130a920321093a87296927671837083a943905297a187a175a192a1a25172513251502121a093a870a87183a94387a175a193814381a25121a053a891a851a850a891849084718387a184a140a1a381a081
private theorem box17503_14_gram1470_checked : box17503_14_gram1470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1469_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1470_run (by decide +kernel)

private def box17503_14_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1469_right.bind (run row17503Orientation.signs 8 0x809490a2a941a0419180409890a2905292a1a251502121a091a851a850a8a28591849084a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1471_run0 : Option (Grid 11) := box17503_14_gram1471_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1471_run0_eq : (box17503_14_gram1469_right.bind (run row17503Orientation.signs 8 0x809490a2a941a0419180409890a2905292a1a251502121a091a851a850a8a28591849084a94384a140a1a381a08182a0)) = box17503_14_gram1471_run0 := by decide +kernel

private def box17503_14_gram1471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1471_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a0419180409890a2905292a1a251502121a091a851a850a8a285))).map Grid.toRows)
private def box17503_14_gram1471_run8 : Option (Grid 11) := box17503_14_gram1471_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1471_run8_eq : (box17503_14_gram1471_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a0419180409890a2905292a1a251502121a091a851a850a8a285)) = box17503_14_gram1471_run8 := by decide +kernel

private def box17503_14_gram1471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1471_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a0419180409890a29052))).map Grid.toRows)
private def box17503_14_gram1471_run16 : Option (Grid 11) := box17503_14_gram1471_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1471_run16_eq : (box17503_14_gram1471_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a0419180409890a29052)) = box17503_14_gram1471_run16 := by decide +kernel

private theorem box17503_14_gram1471_run : box17503_14_gram1469_right.bind (run row17503Orientation.signs 24 0x809490a2a941a0419180409890a2905292a1a251502121a091a851a850a8a28591849084a94384a140a1a381a08182a0) = box17503_14_gram1471_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2a941a0419180409890a2905292a1a251502121a091a851a850a8a28591849084a94384a140a1a381a08182a0 box17503_14_gram1471_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2a941a0419180409890a2905292a1a251502121a091a851a850a8a285 box17503_14_gram1471_run8_eq (box17503_14_gram1471_run16_eq))

def box17503_14_gram1471 : Tree 11 := .close 24 0x809490a2a941a0419180409890a2905292a1a251502121a091a851a850a8a28591849084a94384a140a1a381a08182a0
private theorem box17503_14_gram1471_checked : box17503_14_gram1471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1469_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1471_run (by decide +kernel)

def box17503_14_gram1469 : Tree 11 := .split 14 0xa25121a0a25121a04381a25121a051a887a3954384a1a381a081a251 8 10 (-95875114386182) box17503_14_gram1470 box17503_14_gram1471
private theorem box17503_14_gram1469_checked : box17503_14_gram1469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1468_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1469_run box17503_14_gram1469_left_eq box17503_14_gram1469_right_eq box17503_14_gram1470_checked box17503_14_gram1471_checked

private def box17503_14_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1468_right.bind (run row17503Orientation.signs 7 0xa25121a051a891a487a1a081a251))).map Grid.toRows)
private def box17503_14_gram1472_run0 : Option (Grid 11) := box17503_14_gram1472_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1472_run0_eq : (box17503_14_gram1468_right.bind (run row17503Orientation.signs 7 0xa25121a051a891a487a1a081a251)) = box17503_14_gram1472_run0 := by decide +kernel

private theorem box17503_14_gram1472_run : box17503_14_gram1468_right.bind (run row17503Orientation.signs 7 0xa25121a051a891a487a1a081a251) = box17503_14_gram1472_run0 :=
  box17503_14_gram1472_run0_eq

private def box17503_14_gram1472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1472_run0 0 0 8 10 (-95875114386182) false).map Grid.toRows)
private def box17503_14_gram1472_left : Option (Grid 11) := box17503_14_gram1472_leftRows.map Grid.ofRows
private theorem box17503_14_gram1472_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1472_run0 0 0 8 10 (-95875114386182) false = box17503_14_gram1472_left := by decide +kernel

private def box17503_14_gram1472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1472_run0 0 0 8 10 (-95875114386182) true).map Grid.toRows)
private def box17503_14_gram1472_right : Option (Grid 11) := box17503_14_gram1472_rightRows.map Grid.ofRows
private theorem box17503_14_gram1472_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1472_run0 0 0 8 10 (-95875114386182) true = box17503_14_gram1472_right := by decide +kernel

private def box17503_14_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1472_left.bind (run row17503Orientation.signs 8 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a1325150212130321064a97183954354a1438190813251a94121a053a891a851a890a850a887a3a94387a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1473_run0 : Option (Grid 11) := box17503_14_gram1473_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1473_run0_eq : (box17503_14_gram1472_left.bind (run row17503Orientation.signs 8 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a1325150212130321064a97183954354a1438190813251a94121a053a891a851a890a850a887a3a94387a184a1a381a081a25121a0)) = box17503_14_gram1473_run0 := by decide +kernel

private def box17503_14_gram1473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1473_run0.bind (run row17503Orientation.signs 8 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a1325150212130321064a97183954354a1438190813251a94121a053a891a851a890a850a8))).map Grid.toRows)
private def box17503_14_gram1473_run8 : Option (Grid 11) := box17503_14_gram1473_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1473_run8_eq : (box17503_14_gram1473_run0.bind (run row17503Orientation.signs 8 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a1325150212130321064a97183954354a1438190813251a94121a053a891a851a890a850a8)) = box17503_14_gram1473_run8 := by decide +kernel

private def box17503_14_gram1473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1473_run8.bind (run row17503Orientation.signs 8 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a1325150212130321064a97183954354a143819081))).map Grid.toRows)
private def box17503_14_gram1473_run16 : Option (Grid 11) := box17503_14_gram1473_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1473_run16_eq : (box17503_14_gram1473_run8.bind (run row17503Orientation.signs 8 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a1325150212130321064a97183954354a143819081)) = box17503_14_gram1473_run16 := by decide +kernel

private def box17503_14_gram1473_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1473_run16.bind (run row17503Orientation.signs 8 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a132515021))).map Grid.toRows)
private def box17503_14_gram1473_run24 : Option (Grid 11) := box17503_14_gram1473_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1473_run24_eq : (box17503_14_gram1473_run16.bind (run row17503Orientation.signs 8 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a132515021)) = box17503_14_gram1473_run24 := by decide +kernel

private def box17503_14_gram1473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1473_run24.bind (run row17503Orientation.signs 8 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a2517251))).map Grid.toRows)
private def box17503_14_gram1473_run32 : Option (Grid 11) := box17503_14_gram1473_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1473_run32_eq : (box17503_14_gram1473_run24.bind (run row17503Orientation.signs 8 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a2517251)) = box17503_14_gram1473_run32 := by decide +kernel

private def box17503_14_gram1473_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1473_run32.bind (run row17503Orientation.signs 8 0x2176619464536372725165219180213061203210729661947183))).map Grid.toRows)
private def box17503_14_gram1473_run40 : Option (Grid 11) := box17503_14_gram1473_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1473_run40_eq : (box17503_14_gram1473_run32.bind (run row17503Orientation.signs 8 0x2176619464536372725165219180213061203210729661947183)) = box17503_14_gram1473_run40 := by decide +kernel

private def box17503_14_gram1473_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1473_run40.bind (run row17503Orientation.signs 5 0x21766194645363727251))).map Grid.toRows)
private def box17503_14_gram1473_run48 : Option (Grid 11) := box17503_14_gram1473_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1473_run48_eq : (box17503_14_gram1473_run40.bind (run row17503Orientation.signs 5 0x21766194645363727251)) = box17503_14_gram1473_run48 := by decide +kernel

private theorem box17503_14_gram1473_run : box17503_14_gram1472_left.bind (run row17503Orientation.signs 53 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a1325150212130321064a97183954354a1438190813251a94121a053a891a851a890a850a887a3a94387a184a1a381a081a25121a0) = box17503_14_gram1473_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a1325150212130321064a97183954354a1438190813251a94121a053a891a851a890a850a887a3a94387a184a1a381a081a25121a0 box17503_14_gram1473_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a1325150212130321064a97183954354a1438190813251a94121a053a891a851a890a850a8 box17503_14_gram1473_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a1325150212130321064a97183954354a143819081 box17503_14_gram1473_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a132515021 box17503_14_gram1473_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a2517251 box17503_14_gram1473_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x2176619464536372725165219180213061203210729661947183 box17503_14_gram1473_run40_eq (box17503_14_gram1473_run48_eq))))))

def box17503_14_gram1473 : Tree 11 := .close 53 0x217661946453637272516521918021306120321072966194718390a265929762905287a192a1a251725132512130321087a5605275a1325150212130321064a97183954354a1438190813251a94121a053a891a851a890a850a887a3a94387a184a1a381a081a25121a0
private theorem box17503_14_gram1473_checked : box17503_14_gram1473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1472_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1473_run (by decide +kernel)

private def box17503_14_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1472_right.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a94387a1a25121a093a87183a943954354a14381a25121a093a853a891a851a850a89184908487a3a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1474_run0 : Option (Grid 11) := box17503_14_gram1474_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1474_run0_eq : (box17503_14_gram1472_right.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a94387a1a25121a093a87183a943954354a14381a25121a093a853a891a851a850a89184908487a3a94384a140a1a381a081)) = box17503_14_gram1474_run0 := by decide +kernel

private def box17503_14_gram1474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1474_run0.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a94387a1a25121a093a87183a943954354a14381a25121a093a853a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram1474_run8 : Option (Grid 11) := box17503_14_gram1474_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1474_run8_eq : (box17503_14_gram1474_run0.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a94387a1a25121a093a87183a943954354a14381a25121a093a853a891a851a850a8)) = box17503_14_gram1474_run8 := by decide +kernel

private def box17503_14_gram1474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1474_run8.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a94387a1a25121a093a87183a943954354a1))).map Grid.toRows)
private def box17503_14_gram1474_run16 : Option (Grid 11) := box17503_14_gram1474_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1474_run16_eq : (box17503_14_gram1474_run8.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a94387a1a25121a093a87183a943954354a1)) = box17503_14_gram1474_run16 := by decide +kernel

private def box17503_14_gram1474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1474_run16.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a943))).map Grid.toRows)
private def box17503_14_gram1474_run24 : Option (Grid 11) := box17503_14_gram1474_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1474_run24_eq : (box17503_14_gram1474_run16.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a943)) = box17503_14_gram1474_run24 := by decide +kernel

private def box17503_14_gram1474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1474_run24.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a251))).map Grid.toRows)
private def box17503_14_gram1474_run32 : Option (Grid 11) := box17503_14_gram1474_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1474_run32_eq : (box17503_14_gram1474_run24.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a251)) = box17503_14_gram1474_run32 := by decide +kernel

private def box17503_14_gram1474_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1474_run32.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a8))).map Grid.toRows)
private def box17503_14_gram1474_run40 : Option (Grid 11) := box17503_14_gram1474_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1474_run40_eq : (box17503_14_gram1474_run32.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a8)) = box17503_14_gram1474_run40 := by decide +kernel

private def box17503_14_gram1474_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1474_run40.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a1))).map Grid.toRows)
private def box17503_14_gram1474_run48 : Option (Grid 11) := box17503_14_gram1474_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1474_run48_eq : (box17503_14_gram1474_run40.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a1)) = box17503_14_gram1474_run48 := by decide +kernel

private def box17503_14_gram1474_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1474_run48.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a1))).map Grid.toRows)
private def box17503_14_gram1474_run56 : Option (Grid 11) := box17503_14_gram1474_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1474_run56_eq : (box17503_14_gram1474_run48.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a1)) = box17503_14_gram1474_run56 := by decide +kernel

private def box17503_14_gram1474_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1474_run56.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a8))).map Grid.toRows)
private def box17503_14_gram1474_run64 : Option (Grid 11) := box17503_14_gram1474_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1474_run64_eq : (box17503_14_gram1474_run56.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130927642763254429390527251324097a8)) = box17503_14_gram1474_run64 := by decide +kernel

private def box17503_14_gram1474_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1474_run64.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130))).map Grid.toRows)
private def box17503_14_gram1474_run72 : Option (Grid 11) := box17503_14_gram1474_run72Rows.map Grid.ofRows
private theorem box17503_14_gram1474_run72_eq : (box17503_14_gram1474_run64.bind (run row17503Orientation.signs 8 0x809440939052504292a1a251a94191802130)) = box17503_14_gram1474_run72 := by decide +kernel

private def box17503_14_gram1474_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1474_run72.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_14_gram1474_run80 : Option (Grid 11) := box17503_14_gram1474_run80Rows.map Grid.ofRows
private theorem box17503_14_gram1474_run80_eq : (box17503_14_gram1474_run72.bind (run row17503Orientation.signs 1 0x8094)) = box17503_14_gram1474_run80 := by decide +kernel

private theorem box17503_14_gram1474_run : box17503_14_gram1472_right.bind (run row17503Orientation.signs 81 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a94387a1a25121a093a87183a943954354a14381a25121a093a853a891a851a850a89184908487a3a94384a140a1a381a081) = box17503_14_gram1474_run80 :=
  run_from_eq row17503Orientation.signs 8 73 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a94387a1a25121a093a87183a943954354a14381a25121a093a853a891a851a850a89184908487a3a94384a140a1a381a081 box17503_14_gram1474_run0_eq (run_from_eq row17503Orientation.signs 8 65 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a94387a1a25121a093a87183a943954354a14381a25121a093a853a891a851a850a8 box17503_14_gram1474_run8_eq (run_from_eq row17503Orientation.signs 8 57 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a94387a1a25121a093a87183a943954354a1 box17503_14_gram1474_run16_eq (run_from_eq row17503Orientation.signs 8 49 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a943 box17503_14_gram1474_run24_eq (run_from_eq row17503Orientation.signs 8 41 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a251 box17503_14_gram1474_run32_eq (run_from_eq row17503Orientation.signs 8 33 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a8 box17503_14_gram1474_run40_eq (run_from_eq row17503Orientation.signs 8 25 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a1 box17503_14_gram1474_run48_eq (run_from_eq row17503Orientation.signs 8 17 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a1 box17503_14_gram1474_run56_eq (run_from_eq row17503Orientation.signs 8 9 0x809440939052504292a1a251a94191802130927642763254429390527251324097a8 box17503_14_gram1474_run64_eq (run_from_eq row17503Orientation.signs 8 1 0x809440939052504292a1a251a94191802130 box17503_14_gram1474_run72_eq (box17503_14_gram1474_run80_eq))))))))))

def box17503_14_gram1474 : Tree 11 := .close 81 0x809440939052504292a1a251a94191802130927642763254429390527251324097a895a893a8649792764276a943976287a164a997a893a872967183a943976287a175a174a192a1a251725121a0918097a893a87183a943905287a175a192a1a25142513251502121a095a893a87183a94387a1a25121a093a87183a943954354a14381a25121a093a853a891a851a850a89184908487a3a94384a140a1a381a081
private theorem box17503_14_gram1474_checked : box17503_14_gram1474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1472_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1474_run (by decide +kernel)

def box17503_14_gram1472 : Tree 11 := .split 7 0xa25121a051a891a487a1a081a251 8 10 (-95875114386182) box17503_14_gram1473 box17503_14_gram1474
private theorem box17503_14_gram1472_checked : box17503_14_gram1472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1468_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1472_run box17503_14_gram1472_left_eq box17503_14_gram1472_right_eq box17503_14_gram1473_checked box17503_14_gram1474_checked

def box17503_14_gram1468 : Tree 11 := .split 12 0x745375a154a19381438175a853a851a8a08384a1a3818031 1 10 (120531725100087) box17503_14_gram1469 box17503_14_gram1472
private theorem box17503_14_gram1468_checked : box17503_14_gram1468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1464_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1468_run box17503_14_gram1468_left_eq box17503_14_gram1468_right_eq box17503_14_gram1469_checked box17503_14_gram1472_checked

def box17503_14_gram1464 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (164730420639040) box17503_14_gram1465 box17503_14_gram1468
private theorem box17503_14_gram1464_checked : box17503_14_gram1464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1463_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1464_run box17503_14_gram1464_left_eq box17503_14_gram1464_right_eq box17503_14_gram1465_checked box17503_14_gram1468_checked

private def box17503_14_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1463_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_14_gram1475_run0 : Option (Grid 11) := box17503_14_gram1475_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1475_run0_eq : (box17503_14_gram1463_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_14_gram1475_run0 := by decide +kernel

private theorem box17503_14_gram1475_run : box17503_14_gram1463_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_14_gram1475_run0 :=
  box17503_14_gram1475_run0_eq

private def box17503_14_gram1475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1475_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1475_left : Option (Grid 11) := box17503_14_gram1475_leftRows.map Grid.ofRows
private theorem box17503_14_gram1475_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1475_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1475_left := by decide +kernel

private def box17503_14_gram1475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1475_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1475_right : Option (Grid 11) := box17503_14_gram1475_rightRows.map Grid.ofRows
private theorem box17503_14_gram1475_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1475_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1475_right := by decide +kernel

private def box17503_14_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1475_left.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a940905221a0a285928582a0a28582a09084954354a190a1a981938143814081a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1476_run0 : Option (Grid 11) := box17503_14_gram1476_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1476_run0_eq : (box17503_14_gram1475_left.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a940905221a0a285928582a0a28582a09084954354a190a1a981938143814081a251215053a851a850a8918484a1a381a0818031)) = box17503_14_gram1476_run0 := by decide +kernel

private def box17503_14_gram1476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1476_run0.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a940905221a0a285928582a0a28582a09084954354a190a1a981938143814081a2512150))).map Grid.toRows)
private def box17503_14_gram1476_run8 : Option (Grid 11) := box17503_14_gram1476_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1476_run8_eq : (box17503_14_gram1476_run0.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a940905221a0a285928582a0a28582a09084954354a190a1a981938143814081a2512150)) = box17503_14_gram1476_run8 := by decide +kernel

private def box17503_14_gram1476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1476_run8.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a940905221a0a285928582a0a28582a090849543))).map Grid.toRows)
private def box17503_14_gram1476_run16 : Option (Grid 11) := box17503_14_gram1476_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1476_run16_eq : (box17503_14_gram1476_run8.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a940905221a0a285928582a0a28582a090849543)) = box17503_14_gram1476_run16 := by decide +kernel

private def box17503_14_gram1476_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1476_run16.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a9409052))).map Grid.toRows)
private def box17503_14_gram1476_run24 : Option (Grid 11) := box17503_14_gram1476_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1476_run24_eq : (box17503_14_gram1476_run16.bind (run row17503Orientation.signs 8 0xa8408410409890a2905292a1a9409052)) = box17503_14_gram1476_run24 := by decide +kernel

private theorem box17503_14_gram1476_run : box17503_14_gram1475_left.bind (run row17503Orientation.signs 32 0xa8408410409890a2905292a1a940905221a0a285928582a0a28582a09084954354a190a1a981938143814081a251215053a851a850a8918484a1a381a0818031) = box17503_14_gram1476_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa8408410409890a2905292a1a940905221a0a285928582a0a28582a09084954354a190a1a981938143814081a251215053a851a850a8918484a1a381a0818031 box17503_14_gram1476_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa8408410409890a2905292a1a940905221a0a285928582a0a28582a09084954354a190a1a981938143814081a2512150 box17503_14_gram1476_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa8408410409890a2905292a1a940905221a0a285928582a0a28582a090849543 box17503_14_gram1476_run16_eq (box17503_14_gram1476_run24_eq)))

def box17503_14_gram1476 : Tree 11 := .close 32 0xa8408410409890a2905292a1a940905221a0a285928582a0a28582a09084954354a190a1a981938143814081a251215053a851a850a8918484a1a381a0818031
private theorem box17503_14_gram1476_checked : box17503_14_gram1476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1475_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1476_run (by decide +kernel)

private def box17503_14_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1475_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25191a851a8a981a0818031))).map Grid.toRows)
private def box17503_14_gram1477_run0 : Option (Grid 11) := box17503_14_gram1477_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1477_run0_eq : (box17503_14_gram1475_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25191a851a8a981a0818031)) = box17503_14_gram1477_run0 := by decide +kernel

private def box17503_14_gram1477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1477_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_14_gram1477_run8 : Option (Grid 11) := box17503_14_gram1477_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1477_run8_eq : (box17503_14_gram1477_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_14_gram1477_run8 := by decide +kernel

private theorem box17503_14_gram1477_run : box17503_14_gram1475_right.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a25191a851a8a981a0818031) = box17503_14_gram1477_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a25191a851a8a981a0818031 box17503_14_gram1477_run0_eq (box17503_14_gram1477_run8_eq)

private def box17503_14_gram1477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1477_run8 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1477_left : Option (Grid 11) := box17503_14_gram1477_leftRows.map Grid.ofRows
private theorem box17503_14_gram1477_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1477_run8 0 0 1 10 (120531725100087) false = box17503_14_gram1477_left := by decide +kernel

private def box17503_14_gram1477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1477_run8 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1477_right : Option (Grid 11) := box17503_14_gram1477_rightRows.map Grid.ofRows
private theorem box17503_14_gram1477_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1477_run8 0 0 1 10 (120531725100087) true = box17503_14_gram1477_right := by decide +kernel

private def box17503_14_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1477_left.bind (run row17503Orientation.signs 8 0xa09292a190a1a271a941a0419180a92040987296927690a29762905297a192a1725121a0a285a9439543504375a154a19381438182a053a851a89184908484a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1478_run0 : Option (Grid 11) := box17503_14_gram1478_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1478_run0_eq : (box17503_14_gram1477_left.bind (run row17503Orientation.signs 8 0xa09292a190a1a271a941a0419180a92040987296927690a29762905297a192a1725121a0a285a9439543504375a154a19381438182a053a851a89184908484a140a1a381a081)) = box17503_14_gram1478_run0 := by decide +kernel

private def box17503_14_gram1478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1478_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a271a941a0419180a92040987296927690a29762905297a192a1725121a0a285a9439543504375a154a19381438182a0))).map Grid.toRows)
private def box17503_14_gram1478_run8 : Option (Grid 11) := box17503_14_gram1478_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1478_run8_eq : (box17503_14_gram1478_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a271a941a0419180a92040987296927690a29762905297a192a1725121a0a285a9439543504375a154a19381438182a0)) = box17503_14_gram1478_run8 := by decide +kernel

private def box17503_14_gram1478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1478_run8.bind (run row17503Orientation.signs 8 0xa09292a190a1a271a941a0419180a92040987296927690a29762905297a192a1725121a0a285))).map Grid.toRows)
private def box17503_14_gram1478_run16 : Option (Grid 11) := box17503_14_gram1478_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1478_run16_eq : (box17503_14_gram1478_run8.bind (run row17503Orientation.signs 8 0xa09292a190a1a271a941a0419180a92040987296927690a29762905297a192a1725121a0a285)) = box17503_14_gram1478_run16 := by decide +kernel

private def box17503_14_gram1478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1478_run16.bind (run row17503Orientation.signs 8 0xa09292a190a1a271a941a0419180a920409872969276))).map Grid.toRows)
private def box17503_14_gram1478_run24 : Option (Grid 11) := box17503_14_gram1478_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1478_run24_eq : (box17503_14_gram1478_run16.bind (run row17503Orientation.signs 8 0xa09292a190a1a271a941a0419180a920409872969276)) = box17503_14_gram1478_run24 := by decide +kernel

private def box17503_14_gram1478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1478_run24.bind (run row17503Orientation.signs 3 0xa09292a190a1))).map Grid.toRows)
private def box17503_14_gram1478_run32 : Option (Grid 11) := box17503_14_gram1478_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1478_run32_eq : (box17503_14_gram1478_run24.bind (run row17503Orientation.signs 3 0xa09292a190a1)) = box17503_14_gram1478_run32 := by decide +kernel

private theorem box17503_14_gram1478_run : box17503_14_gram1477_left.bind (run row17503Orientation.signs 35 0xa09292a190a1a271a941a0419180a92040987296927690a29762905297a192a1725121a0a285a9439543504375a154a19381438182a053a851a89184908484a140a1a381a081) = box17503_14_gram1478_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa09292a190a1a271a941a0419180a92040987296927690a29762905297a192a1725121a0a285a9439543504375a154a19381438182a053a851a89184908484a140a1a381a081 box17503_14_gram1478_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa09292a190a1a271a941a0419180a92040987296927690a29762905297a192a1725121a0a285a9439543504375a154a19381438182a0 box17503_14_gram1478_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa09292a190a1a271a941a0419180a92040987296927690a29762905297a192a1725121a0a285 box17503_14_gram1478_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa09292a190a1a271a941a0419180a920409872969276 box17503_14_gram1478_run24_eq (box17503_14_gram1478_run32_eq))))

def box17503_14_gram1478 : Tree 11 := .close 35 0xa09292a190a1a271a941a0419180a92040987296927690a29762905297a192a1725121a0a285a9439543504375a154a19381438182a053a851a89184908484a140a1a381a081
private theorem box17503_14_gram1478_checked : box17503_14_gram1478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1477_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1478_run (by decide +kernel)

private def box17503_14_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1477_right.bind (run row17503Orientation.signs 8 0x93a87296a94392a193a8a943954354a19381438182a021a0918484a1a381a081))).map Grid.toRows)
private def box17503_14_gram1479_run0 : Option (Grid 11) := box17503_14_gram1479_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1479_run0_eq : (box17503_14_gram1477_right.bind (run row17503Orientation.signs 8 0x93a87296a94392a193a8a943954354a19381438182a021a0918484a1a381a081)) = box17503_14_gram1479_run0 := by decide +kernel

private def box17503_14_gram1479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1479_run0.bind (run row17503Orientation.signs 8 0x93a87296a94392a193a8a943954354a1))).map Grid.toRows)
private def box17503_14_gram1479_run8 : Option (Grid 11) := box17503_14_gram1479_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1479_run8_eq : (box17503_14_gram1479_run0.bind (run row17503Orientation.signs 8 0x93a87296a94392a193a8a943954354a1)) = box17503_14_gram1479_run8 := by decide +kernel

private theorem box17503_14_gram1479_run : box17503_14_gram1477_right.bind (run row17503Orientation.signs 16 0x93a87296a94392a193a8a943954354a19381438182a021a0918484a1a381a081) = box17503_14_gram1479_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a87296a94392a193a8a943954354a19381438182a021a0918484a1a381a081 box17503_14_gram1479_run0_eq (box17503_14_gram1479_run8_eq)

private def box17503_14_gram1479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1479_run8 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1479_left : Option (Grid 11) := box17503_14_gram1479_leftRows.map Grid.ofRows
private theorem box17503_14_gram1479_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1479_run8 0 0 8 10 (-83546809029229) false = box17503_14_gram1479_left := by decide +kernel

private def box17503_14_gram1479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1479_run8 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1479_right : Option (Grid 11) := box17503_14_gram1479_rightRows.map Grid.ofRows
private theorem box17503_14_gram1479_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1479_run8 0 0 8 10 (-83546809029229) true = box17503_14_gram1479_right := by decide +kernel

private def box17503_14_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1479_left.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098a28590a2905292a1502182a021a091a851a850a8a28591849084a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1480_run0 : Option (Grid 11) := box17503_14_gram1480_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1480_run0_eq : (box17503_14_gram1479_left.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098a28590a2905292a1502182a021a091a851a850a8a28591849084a94384a140a1a381a081)) = box17503_14_gram1480_run0 := by decide +kernel

private def box17503_14_gram1480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1480_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098a28590a2905292a1502182a021a091a851a850a8))).map Grid.toRows)
private def box17503_14_gram1480_run8 : Option (Grid 11) := box17503_14_gram1480_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1480_run8_eq : (box17503_14_gram1480_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098a28590a2905292a1502182a021a091a851a850a8)) = box17503_14_gram1480_run8 := by decide +kernel

private def box17503_14_gram1480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1480_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098a28590a2))).map Grid.toRows)
private def box17503_14_gram1480_run16 : Option (Grid 11) := box17503_14_gram1480_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1480_run16_eq : (box17503_14_gram1480_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a941a0418490a98091804098a28590a2)) = box17503_14_gram1480_run16 := by decide +kernel

private def box17503_14_gram1480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1480_run16.bind (run row17503Orientation.signs 3 0x908490a240a1))).map Grid.toRows)
private def box17503_14_gram1480_run24 : Option (Grid 11) := box17503_14_gram1480_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1480_run24_eq : (box17503_14_gram1480_run16.bind (run row17503Orientation.signs 3 0x908490a240a1)) = box17503_14_gram1480_run24 := by decide +kernel

private theorem box17503_14_gram1480_run : box17503_14_gram1479_left.bind (run row17503Orientation.signs 27 0x908490a240a1a941a0418490a98091804098a28590a2905292a1502182a021a091a851a850a8a28591849084a94384a140a1a381a081) = box17503_14_gram1480_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x908490a240a1a941a0418490a98091804098a28590a2905292a1502182a021a091a851a850a8a28591849084a94384a140a1a381a081 box17503_14_gram1480_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x908490a240a1a941a0418490a98091804098a28590a2905292a1502182a021a091a851a850a8 box17503_14_gram1480_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x908490a240a1a941a0418490a98091804098a28590a2 box17503_14_gram1480_run16_eq (box17503_14_gram1480_run24_eq)))

def box17503_14_gram1480 : Tree 11 := .close 27 0x908490a240a1a941a0418490a98091804098a28590a2905292a1502182a021a091a851a850a8a28591849084a94384a140a1a381a081
private theorem box17503_14_gram1480_checked : box17503_14_gram1480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1479_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1480_run (by decide +kernel)

private def box17503_14_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1479_right.bind (run row17503Orientation.signs 8 0x32a993a832a772969276a285a943976292a14381725182a021a097a875a893a851a8a285918487a3a94387a184a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1481_run0 : Option (Grid 11) := box17503_14_gram1481_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1481_run0_eq : (box17503_14_gram1479_right.bind (run row17503Orientation.signs 8 0x32a993a832a772969276a285a943976292a14381725182a021a097a875a893a851a8a285918487a3a94387a184a1a381a08182a0)) = box17503_14_gram1481_run0 := by decide +kernel

private def box17503_14_gram1481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1481_run0.bind (run row17503Orientation.signs 8 0x32a993a832a772969276a285a943976292a14381725182a021a097a875a893a851a8a285))).map Grid.toRows)
private def box17503_14_gram1481_run8 : Option (Grid 11) := box17503_14_gram1481_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1481_run8_eq : (box17503_14_gram1481_run0.bind (run row17503Orientation.signs 8 0x32a993a832a772969276a285a943976292a14381725182a021a097a875a893a851a8a285)) = box17503_14_gram1481_run8 := by decide +kernel

private def box17503_14_gram1481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1481_run8.bind (run row17503Orientation.signs 8 0x32a993a832a772969276a285a943976292a14381))).map Grid.toRows)
private def box17503_14_gram1481_run16 : Option (Grid 11) := box17503_14_gram1481_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1481_run16_eq : (box17503_14_gram1481_run8.bind (run row17503Orientation.signs 8 0x32a993a832a772969276a285a943976292a14381)) = box17503_14_gram1481_run16 := by decide +kernel

private def box17503_14_gram1481_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1481_run16.bind (run row17503Orientation.signs 2 0x32a993a8))).map Grid.toRows)
private def box17503_14_gram1481_run24 : Option (Grid 11) := box17503_14_gram1481_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1481_run24_eq : (box17503_14_gram1481_run16.bind (run row17503Orientation.signs 2 0x32a993a8)) = box17503_14_gram1481_run24 := by decide +kernel

private theorem box17503_14_gram1481_run : box17503_14_gram1479_right.bind (run row17503Orientation.signs 26 0x32a993a832a772969276a285a943976292a14381725182a021a097a875a893a851a8a285918487a3a94387a184a1a381a08182a0) = box17503_14_gram1481_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x32a993a832a772969276a285a943976292a14381725182a021a097a875a893a851a8a285918487a3a94387a184a1a381a08182a0 box17503_14_gram1481_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x32a993a832a772969276a285a943976292a14381725182a021a097a875a893a851a8a285 box17503_14_gram1481_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x32a993a832a772969276a285a943976292a14381 box17503_14_gram1481_run16_eq (box17503_14_gram1481_run24_eq)))

def box17503_14_gram1481 : Tree 11 := .close 26 0x32a993a832a772969276a285a943976292a14381725182a021a097a875a893a851a8a285918487a3a94387a184a1a381a08182a0
private theorem box17503_14_gram1481_checked : box17503_14_gram1481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1479_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1481_run (by decide +kernel)

def box17503_14_gram1479 : Tree 11 := .split 16 0x93a87296a94392a193a8a943954354a19381438182a021a0918484a1a381a081 8 10 (-83546809029229) box17503_14_gram1480 box17503_14_gram1481
private theorem box17503_14_gram1479_checked : box17503_14_gram1479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1477_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1479_run box17503_14_gram1479_left_eq box17503_14_gram1479_right_eq box17503_14_gram1480_checked box17503_14_gram1481_checked

def box17503_14_gram1477 : Tree 11 := .split 10 0xa28582a0a28582a0a25191a851a8a981a0818031 1 10 (120531725100087) box17503_14_gram1478 box17503_14_gram1479
private theorem box17503_14_gram1477_checked : box17503_14_gram1477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1475_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1477_run box17503_14_gram1477_left_eq box17503_14_gram1477_right_eq box17503_14_gram1478_checked box17503_14_gram1479_checked

def box17503_14_gram1475 : Tree 11 := .split 3 0x9031938191a8 1 8 (164730420639040) box17503_14_gram1476 box17503_14_gram1477
private theorem box17503_14_gram1475_checked : box17503_14_gram1475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1463_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1475_run box17503_14_gram1475_left_eq box17503_14_gram1475_right_eq box17503_14_gram1476_checked box17503_14_gram1477_checked

def box17503_14_gram1463 : Tree 11 := .split 2 0x91a451a4 8 10 (-89710961707705) box17503_14_gram1464 box17503_14_gram1475
private theorem box17503_14_gram1463_checked : box17503_14_gram1463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1451_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1463_run box17503_14_gram1463_left_eq box17503_14_gram1463_right_eq box17503_14_gram1464_checked box17503_14_gram1475_checked

def box17503_14_gram1451 : Tree 11 := .split 0 0x0 1 10 (114367572421611) box17503_14_gram1452 box17503_14_gram1463
theorem box17503_14_gram1451_checked : box17503_14_gram1451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1450_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1451_run box17503_14_gram1451_left_eq box17503_14_gram1451_right_eq box17503_14_gram1452_checked box17503_14_gram1463_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

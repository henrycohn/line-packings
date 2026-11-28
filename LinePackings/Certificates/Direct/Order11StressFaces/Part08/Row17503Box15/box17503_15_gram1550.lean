module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram1550_run : box17503_15_gram1549_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1549_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1549_left

private def box17503_15_gram1550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1549_left 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram1550_left : Option (Grid 11) := box17503_15_gram1550_leftRows.map Grid.ofRows
private theorem box17503_15_gram1550_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1549_left 0 0 8 10 (-90587810997658) false = box17503_15_gram1550_left := by decide +kernel

private def box17503_15_gram1550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1549_left 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram1550_right : Option (Grid 11) := box17503_15_gram1550_rightRows.map Grid.ofRows
private theorem box17503_15_gram1550_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1549_left 0 0 8 10 (-90587810997658) true = box17503_15_gram1550_right := by decide +kernel

private def box17503_15_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1550_left.bind (run row17503Orientation.signs 5 0xa251a03151a882a5a381))).map Grid.toRows)
private def box17503_15_gram1551_run0 : Option (Grid 11) := box17503_15_gram1551_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1551_run0_eq : (box17503_15_gram1550_left.bind (run row17503Orientation.signs 5 0xa251a03151a882a5a381)) = box17503_15_gram1551_run0 := by decide +kernel

private theorem box17503_15_gram1551_run : box17503_15_gram1550_left.bind (run row17503Orientation.signs 5 0xa251a03151a882a5a381) = box17503_15_gram1551_run0 :=
  box17503_15_gram1551_run0_eq

private def box17503_15_gram1551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1551_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1551_left : Option (Grid 11) := box17503_15_gram1551_leftRows.map Grid.ofRows
private theorem box17503_15_gram1551_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1551_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1551_left := by decide +kernel

private def box17503_15_gram1551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1551_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1551_right : Option (Grid 11) := box17503_15_gram1551_rightRows.map Grid.ofRows
private theorem box17503_15_gram1551_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1551_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1551_right := by decide +kernel

private def box17503_15_gram1552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1551_left.bind (run row17503Orientation.signs 8 0xa8408410409890a2a941918091a2905292a121a0a28591a282a021a0a28582a0a980a2859084954354a190a1a981938143814081903182a053a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_15_gram1552_run0 : Option (Grid 11) := box17503_15_gram1552_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1552_run0_eq : (box17503_15_gram1551_left.bind (run row17503Orientation.signs 8 0xa8408410409890a2a941918091a2905292a121a0a28591a282a021a0a28582a0a980a2859084954354a190a1a981938143814081903182a053a850a89384918484a14381a0818031)) = box17503_15_gram1552_run0 := by decide +kernel

private def box17503_15_gram1552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1552_run0.bind (run row17503Orientation.signs 8 0xa8408410409890a2a941918091a2905292a121a0a28591a282a021a0a28582a0a980a2859084954354a190a1a981938143814081903182a0))).map Grid.toRows)
private def box17503_15_gram1552_run8 : Option (Grid 11) := box17503_15_gram1552_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1552_run8_eq : (box17503_15_gram1552_run0.bind (run row17503Orientation.signs 8 0xa8408410409890a2a941918091a2905292a121a0a28591a282a021a0a28582a0a980a2859084954354a190a1a981938143814081903182a0)) = box17503_15_gram1552_run8 := by decide +kernel

private def box17503_15_gram1552_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1552_run8.bind (run row17503Orientation.signs 8 0xa8408410409890a2a941918091a2905292a121a0a28591a282a021a0a28582a0a980a28590849543))).map Grid.toRows)
private def box17503_15_gram1552_run16 : Option (Grid 11) := box17503_15_gram1552_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1552_run16_eq : (box17503_15_gram1552_run8.bind (run row17503Orientation.signs 8 0xa8408410409890a2a941918091a2905292a121a0a28591a282a021a0a28582a0a980a28590849543)) = box17503_15_gram1552_run16 := by decide +kernel

private def box17503_15_gram1552_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1552_run16.bind (run row17503Orientation.signs 8 0xa8408410409890a2a941918091a2905292a121a0a28591a2))).map Grid.toRows)
private def box17503_15_gram1552_run24 : Option (Grid 11) := box17503_15_gram1552_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1552_run24_eq : (box17503_15_gram1552_run16.bind (run row17503Orientation.signs 8 0xa8408410409890a2a941918091a2905292a121a0a28591a2)) = box17503_15_gram1552_run24 := by decide +kernel

private def box17503_15_gram1552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1552_run24.bind (run row17503Orientation.signs 4 0xa8408410409890a2))).map Grid.toRows)
private def box17503_15_gram1552_run32 : Option (Grid 11) := box17503_15_gram1552_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1552_run32_eq : (box17503_15_gram1552_run24.bind (run row17503Orientation.signs 4 0xa8408410409890a2)) = box17503_15_gram1552_run32 := by decide +kernel

private theorem box17503_15_gram1552_run : box17503_15_gram1551_left.bind (run row17503Orientation.signs 36 0xa8408410409890a2a941918091a2905292a121a0a28591a282a021a0a28582a0a980a2859084954354a190a1a981938143814081903182a053a850a89384918484a14381a0818031) = box17503_15_gram1552_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa8408410409890a2a941918091a2905292a121a0a28591a282a021a0a28582a0a980a2859084954354a190a1a981938143814081903182a053a850a89384918484a14381a0818031 box17503_15_gram1552_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa8408410409890a2a941918091a2905292a121a0a28591a282a021a0a28582a0a980a2859084954354a190a1a981938143814081903182a0 box17503_15_gram1552_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa8408410409890a2a941918091a2905292a121a0a28591a282a021a0a28582a0a980a28590849543 box17503_15_gram1552_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa8408410409890a2a941918091a2905292a121a0a28591a2 box17503_15_gram1552_run24_eq (box17503_15_gram1552_run32_eq))))

def box17503_15_gram1552 : Tree 11 := .close 36 0xa8408410409890a2a941918091a2905292a121a0a28591a282a021a0a28582a0a980a2859084954354a190a1a981938143814081903182a053a850a89384918484a14381a0818031
private theorem box17503_15_gram1552_checked : box17503_15_gram1552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1551_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1552_run (by decide +kernel)

private def box17503_15_gram1553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1551_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a087a575a190a1a251a941903191a851a89381a0818031))).map Grid.toRows)
private def box17503_15_gram1553_run0 : Option (Grid 11) := box17503_15_gram1553_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1553_run0_eq : (box17503_15_gram1551_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a087a575a190a1a251a941903191a851a89381a0818031)) = box17503_15_gram1553_run0 := by decide +kernel

private def box17503_15_gram1553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1553_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a087a575a190a1))).map Grid.toRows)
private def box17503_15_gram1553_run8 : Option (Grid 11) := box17503_15_gram1553_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1553_run8_eq : (box17503_15_gram1553_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a087a575a190a1)) = box17503_15_gram1553_run8 := by decide +kernel

private def box17503_15_gram1553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1553_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_15_gram1553_run16 : Option (Grid 11) := box17503_15_gram1553_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1553_run16_eq : (box17503_15_gram1553_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram1553_run16 := by decide +kernel

private theorem box17503_15_gram1553_run : box17503_15_gram1551_right.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a25121a087a575a190a1a251a941903191a851a89381a0818031) = box17503_15_gram1553_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a25121a087a575a190a1a251a941903191a851a89381a0818031 box17503_15_gram1553_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a25121a087a575a190a1 box17503_15_gram1553_run8_eq (box17503_15_gram1553_run16_eq))

private def box17503_15_gram1553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1553_run16 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1553_left : Option (Grid 11) := box17503_15_gram1553_leftRows.map Grid.ofRows
private theorem box17503_15_gram1553_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1553_run16 0 0 1 10 (109005771662428) false = box17503_15_gram1553_left := by decide +kernel

private def box17503_15_gram1553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1553_run16 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1553_right : Option (Grid 11) := box17503_15_gram1553_rightRows.map Grid.ofRows
private theorem box17503_15_gram1553_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1553_run16 0 0 1 10 (109005771662428) true = box17503_15_gram1553_right := by decide +kernel

private def box17503_15_gram1554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1553_left.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a1a271725121a0a92021a972969276a285a94397a175a192a193814381a2517251a94182a021a051a850a89184908475a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1554_run0 : Option (Grid 11) := box17503_15_gram1554_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1554_run0_eq : (box17503_15_gram1553_left.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a1a271725121a0a92021a972969276a285a94397a175a192a193814381a2517251a94182a021a051a850a89184908475a184a140a1a381a081)) = box17503_15_gram1554_run0 := by decide +kernel

private def box17503_15_gram1554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1554_run0.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a1a271725121a0a92021a972969276a285a94397a175a192a193814381a2517251a94182a021a051a8))).map Grid.toRows)
private def box17503_15_gram1554_run8 : Option (Grid 11) := box17503_15_gram1554_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1554_run8_eq : (box17503_15_gram1554_run0.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a1a271725121a0a92021a972969276a285a94397a175a192a193814381a2517251a94182a021a051a8)) = box17503_15_gram1554_run8 := by decide +kernel

private def box17503_15_gram1554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1554_run8.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a1a271725121a0a92021a972969276a285a94397a175a192a1))).map Grid.toRows)
private def box17503_15_gram1554_run16 : Option (Grid 11) := box17503_15_gram1554_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1554_run16_eq : (box17503_15_gram1554_run8.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a1a271725121a0a92021a972969276a285a94397a175a192a1)) = box17503_15_gram1554_run16 := by decide +kernel

private def box17503_15_gram1554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1554_run16.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a1a271725121a0a920))).map Grid.toRows)
private def box17503_15_gram1554_run24 : Option (Grid 11) := box17503_15_gram1554_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1554_run24_eq : (box17503_15_gram1554_run16.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a1a271725121a0a920)) = box17503_15_gram1554_run24 := by decide +kernel

private def box17503_15_gram1554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1554_run24.bind (run row17503Orientation.signs 3 0x907390a27092))).map Grid.toRows)
private def box17503_15_gram1554_run32 : Option (Grid 11) := box17503_15_gram1554_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1554_run32_eq : (box17503_15_gram1554_run24.bind (run row17503Orientation.signs 3 0x907390a27092)) = box17503_15_gram1554_run32 := by decide +kernel

private theorem box17503_15_gram1554_run : box17503_15_gram1553_left.bind (run row17503Orientation.signs 35 0x907390a270929762905297a192a1a271725121a0a92021a972969276a285a94397a175a192a193814381a2517251a94182a021a051a850a89184908475a184a140a1a381a081) = box17503_15_gram1554_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x907390a270929762905297a192a1a271725121a0a92021a972969276a285a94397a175a192a193814381a2517251a94182a021a051a850a89184908475a184a140a1a381a081 box17503_15_gram1554_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x907390a270929762905297a192a1a271725121a0a92021a972969276a285a94397a175a192a193814381a2517251a94182a021a051a8 box17503_15_gram1554_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x907390a270929762905297a192a1a271725121a0a92021a972969276a285a94397a175a192a1 box17503_15_gram1554_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x907390a270929762905297a192a1a271725121a0a920 box17503_15_gram1554_run24_eq (box17503_15_gram1554_run32_eq))))

def box17503_15_gram1554 : Tree 11 := .close 35 0x907390a270929762905297a192a1a271725121a0a92021a972969276a285a94397a175a192a193814381a2517251a94182a021a051a850a89184908475a184a140a1a381a081
private theorem box17503_15_gram1554_checked : box17503_15_gram1554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1553_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1554_run (by decide +kernel)

private def box17503_15_gram1555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1553_right.bind (run row17503Orientation.signs 8 0x954375a154a19381438153a851a8a081))).map Grid.toRows)
private def box17503_15_gram1555_run0 : Option (Grid 11) := box17503_15_gram1555_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1555_run0_eq : (box17503_15_gram1553_right.bind (run row17503Orientation.signs 8 0x954375a154a19381438153a851a8a081)) = box17503_15_gram1555_run0 := by decide +kernel

private theorem box17503_15_gram1555_run : box17503_15_gram1553_right.bind (run row17503Orientation.signs 8 0x954375a154a19381438153a851a8a081) = box17503_15_gram1555_run0 :=
  box17503_15_gram1555_run0_eq

private def box17503_15_gram1555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1555_run0 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram1555_left : Option (Grid 11) := box17503_15_gram1555_leftRows.map Grid.ofRows
private theorem box17503_15_gram1555_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1555_run0 0 0 8 10 (-96727131219248) false = box17503_15_gram1555_left := by decide +kernel

private def box17503_15_gram1555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1555_run0 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram1555_right : Option (Grid 11) := box17503_15_gram1555_rightRows.map Grid.ofRows
private theorem box17503_15_gram1555_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1555_run0 0 0 8 10 (-96727131219248) true = box17503_15_gram1555_right := by decide +kernel

private def box17503_15_gram1556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1555_left.bind (run row17503Orientation.signs 8 0xa092905292a190a1a271a9419180a9207296927690a29762905297a192a1a2517251a941502121a091a851a850a8a28591849084718387a184a140a1a081))).map Grid.toRows)
private def box17503_15_gram1556_run0 : Option (Grid 11) := box17503_15_gram1556_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1556_run0_eq : (box17503_15_gram1555_left.bind (run row17503Orientation.signs 8 0xa092905292a190a1a271a9419180a9207296927690a29762905297a192a1a2517251a941502121a091a851a850a8a28591849084718387a184a140a1a081)) = box17503_15_gram1556_run0 := by decide +kernel

private def box17503_15_gram1556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1556_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a1a271a9419180a9207296927690a29762905297a192a1a2517251a941502121a091a851a850a8))).map Grid.toRows)
private def box17503_15_gram1556_run8 : Option (Grid 11) := box17503_15_gram1556_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1556_run8_eq : (box17503_15_gram1556_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a1a271a9419180a9207296927690a29762905297a192a1a2517251a941502121a091a851a850a8)) = box17503_15_gram1556_run8 := by decide +kernel

private def box17503_15_gram1556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1556_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a1a271a9419180a9207296927690a29762905297a192a1))).map Grid.toRows)
private def box17503_15_gram1556_run16 : Option (Grid 11) := box17503_15_gram1556_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1556_run16_eq : (box17503_15_gram1556_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a1a271a9419180a9207296927690a29762905297a192a1)) = box17503_15_gram1556_run16 := by decide +kernel

private def box17503_15_gram1556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1556_run16.bind (run row17503Orientation.signs 7 0xa092905292a190a1a271a9419180))).map Grid.toRows)
private def box17503_15_gram1556_run24 : Option (Grid 11) := box17503_15_gram1556_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1556_run24_eq : (box17503_15_gram1556_run16.bind (run row17503Orientation.signs 7 0xa092905292a190a1a271a9419180)) = box17503_15_gram1556_run24 := by decide +kernel

private theorem box17503_15_gram1556_run : box17503_15_gram1555_left.bind (run row17503Orientation.signs 31 0xa092905292a190a1a271a9419180a9207296927690a29762905297a192a1a2517251a941502121a091a851a850a8a28591849084718387a184a140a1a081) = box17503_15_gram1556_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa092905292a190a1a271a9419180a9207296927690a29762905297a192a1a2517251a941502121a091a851a850a8a28591849084718387a184a140a1a081 box17503_15_gram1556_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa092905292a190a1a271a9419180a9207296927690a29762905297a192a1a2517251a941502121a091a851a850a8 box17503_15_gram1556_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa092905292a190a1a271a9419180a9207296927690a29762905297a192a1 box17503_15_gram1556_run16_eq (box17503_15_gram1556_run24_eq)))

def box17503_15_gram1556 : Tree 11 := .close 31 0xa092905292a190a1a271a9419180a9207296927690a29762905297a192a1a2517251a941502121a091a851a850a8a28591849084718387a184a140a1a081
private theorem box17503_15_gram1556_checked : box17503_15_gram1556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1555_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1556_run (by decide +kernel)

private def box17503_15_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1555_right.bind (run row17503Orientation.signs 8 0x421021a9a298409882a772969276a285a94390a29762905297a192a142a193814381a25172514251a94182a021a091a851a850a8a285918487a384a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1557_run0 : Option (Grid 11) := box17503_15_gram1557_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1557_run0_eq : (box17503_15_gram1555_right.bind (run row17503Orientation.signs 8 0x421021a9a298409882a772969276a285a94390a29762905297a192a142a193814381a25172514251a94182a021a091a851a850a8a285918487a384a1a381a08182a0)) = box17503_15_gram1557_run0 := by decide +kernel

private def box17503_15_gram1557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1557_run0.bind (run row17503Orientation.signs 8 0x421021a9a298409882a772969276a285a94390a29762905297a192a142a193814381a25172514251a94182a021a091a851a8))).map Grid.toRows)
private def box17503_15_gram1557_run8 : Option (Grid 11) := box17503_15_gram1557_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1557_run8_eq : (box17503_15_gram1557_run0.bind (run row17503Orientation.signs 8 0x421021a9a298409882a772969276a285a94390a29762905297a192a142a193814381a25172514251a94182a021a091a851a8)) = box17503_15_gram1557_run8 := by decide +kernel

private def box17503_15_gram1557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1557_run8.bind (run row17503Orientation.signs 8 0x421021a9a298409882a772969276a285a94390a29762905297a192a142a193814381))).map Grid.toRows)
private def box17503_15_gram1557_run16 : Option (Grid 11) := box17503_15_gram1557_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1557_run16_eq : (box17503_15_gram1557_run8.bind (run row17503Orientation.signs 8 0x421021a9a298409882a772969276a285a94390a29762905297a192a142a193814381)) = box17503_15_gram1557_run16 := by decide +kernel

private def box17503_15_gram1557_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1557_run16.bind (run row17503Orientation.signs 8 0x421021a9a298409882a772969276a285a943))).map Grid.toRows)
private def box17503_15_gram1557_run24 : Option (Grid 11) := box17503_15_gram1557_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1557_run24_eq : (box17503_15_gram1557_run16.bind (run row17503Orientation.signs 8 0x421021a9a298409882a772969276a285a943)) = box17503_15_gram1557_run24 := by decide +kernel

private def box17503_15_gram1557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1557_run24.bind (run row17503Orientation.signs 1 0x4210))).map Grid.toRows)
private def box17503_15_gram1557_run32 : Option (Grid 11) := box17503_15_gram1557_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1557_run32_eq : (box17503_15_gram1557_run24.bind (run row17503Orientation.signs 1 0x4210)) = box17503_15_gram1557_run32 := by decide +kernel

private theorem box17503_15_gram1557_run : box17503_15_gram1555_right.bind (run row17503Orientation.signs 33 0x421021a9a298409882a772969276a285a94390a29762905297a192a142a193814381a25172514251a94182a021a091a851a850a8a285918487a384a1a381a08182a0) = box17503_15_gram1557_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x421021a9a298409882a772969276a285a94390a29762905297a192a142a193814381a25172514251a94182a021a091a851a850a8a285918487a384a1a381a08182a0 box17503_15_gram1557_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x421021a9a298409882a772969276a285a94390a29762905297a192a142a193814381a25172514251a94182a021a091a851a8 box17503_15_gram1557_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x421021a9a298409882a772969276a285a94390a29762905297a192a142a193814381 box17503_15_gram1557_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x421021a9a298409882a772969276a285a943 box17503_15_gram1557_run24_eq (box17503_15_gram1557_run32_eq))))

def box17503_15_gram1557 : Tree 11 := .close 33 0x421021a9a298409882a772969276a285a94390a29762905297a192a142a193814381a25172514251a94182a021a091a851a850a8a285918487a384a1a381a08182a0
private theorem box17503_15_gram1557_checked : box17503_15_gram1557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1555_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1557_run (by decide +kernel)

def box17503_15_gram1555 : Tree 11 := .split 8 0x954375a154a19381438153a851a8a081 8 10 (-96727131219248) box17503_15_gram1556 box17503_15_gram1557
private theorem box17503_15_gram1555_checked : box17503_15_gram1555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1553_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1555_run box17503_15_gram1555_left_eq box17503_15_gram1555_right_eq box17503_15_gram1556_checked box17503_15_gram1557_checked

def box17503_15_gram1553 : Tree 11 := .split 17 0xa28582a0a28582a0a25121a087a575a190a1a251a941903191a851a89381a0818031 1 10 (109005771662428) box17503_15_gram1554 box17503_15_gram1555
private theorem box17503_15_gram1553_checked : box17503_15_gram1553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1551_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1553_run box17503_15_gram1553_left_eq box17503_15_gram1553_right_eq box17503_15_gram1554_checked box17503_15_gram1555_checked

def box17503_15_gram1551 : Tree 11 := .split 5 0xa251a03151a882a5a381 1 8 (165292165390749) box17503_15_gram1552 box17503_15_gram1553
private theorem box17503_15_gram1551_checked : box17503_15_gram1551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1550_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1551_run box17503_15_gram1551_left_eq box17503_15_gram1551_right_eq box17503_15_gram1552_checked box17503_15_gram1553_checked

private def box17503_15_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1550_right.bind (run row17503Orientation.signs 3 0xa25191a851a8))).map Grid.toRows)
private def box17503_15_gram1558_run0 : Option (Grid 11) := box17503_15_gram1558_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1558_run0_eq : (box17503_15_gram1550_right.bind (run row17503Orientation.signs 3 0xa25191a851a8)) = box17503_15_gram1558_run0 := by decide +kernel

private theorem box17503_15_gram1558_run : box17503_15_gram1550_right.bind (run row17503Orientation.signs 3 0xa25191a851a8) = box17503_15_gram1558_run0 :=
  box17503_15_gram1558_run0_eq

private def box17503_15_gram1558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1558_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1558_left : Option (Grid 11) := box17503_15_gram1558_leftRows.map Grid.ofRows
private theorem box17503_15_gram1558_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1558_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1558_left := by decide +kernel

private def box17503_15_gram1558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1558_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1558_right : Option (Grid 11) := box17503_15_gram1558_rightRows.map Grid.ofRows
private theorem box17503_15_gram1558_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1558_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1558_right := by decide +kernel

private def box17503_15_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1558_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a940a285905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram1559_run0 : Option (Grid 11) := box17503_15_gram1559_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1559_run0_eq : (box17503_15_gram1558_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a940a285905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031)) = box17503_15_gram1559_run0 := by decide +kernel

private def box17503_15_gram1559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1559_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a940a285905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a8))).map Grid.toRows)
private def box17503_15_gram1559_run8 : Option (Grid 11) := box17503_15_gram1559_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1559_run8_eq : (box17503_15_gram1559_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a940a285905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a8)) = box17503_15_gram1559_run8 := by decide +kernel

private def box17503_15_gram1559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1559_run8.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a940a285905292a182a021a0a28582a0a28590849543))).map Grid.toRows)
private def box17503_15_gram1559_run16 : Option (Grid 11) := box17503_15_gram1559_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1559_run16_eq : (box17503_15_gram1559_run8.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a940a285905292a182a021a0a28582a0a28590849543)) = box17503_15_gram1559_run16 := by decide +kernel

private def box17503_15_gram1559_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1559_run16.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a940a2859052))).map Grid.toRows)
private def box17503_15_gram1559_run24 : Option (Grid 11) := box17503_15_gram1559_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1559_run24_eq : (box17503_15_gram1559_run16.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a940a2859052)) = box17503_15_gram1559_run24 := by decide +kernel

private def box17503_15_gram1559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1559_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_15_gram1559_run32 : Option (Grid 11) := box17503_15_gram1559_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1559_run32_eq : (box17503_15_gram1559_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_15_gram1559_run32 := by decide +kernel

private theorem box17503_15_gram1559_run : box17503_15_gram1558_left.bind (run row17503Orientation.signs 33 0x927697a192a172a121a0a980a940a285905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031) = box17503_15_gram1559_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x927697a192a172a121a0a980a940a285905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031 box17503_15_gram1559_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x927697a192a172a121a0a980a940a285905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a8 box17503_15_gram1559_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x927697a192a172a121a0a980a940a285905292a182a021a0a28582a0a28590849543 box17503_15_gram1559_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a172a121a0a980a940a2859052 box17503_15_gram1559_run24_eq (box17503_15_gram1559_run32_eq))))

def box17503_15_gram1559 : Tree 11 := .close 33 0x927697a192a172a121a0a980a940a285905292a182a021a0a28582a0a2859084954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_15_gram1559_checked : box17503_15_gram1559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1558_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1559_run (by decide +kernel)

private def box17503_15_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1558_right.bind (run row17503Orientation.signs 8 0x53a8a321a28582a03210a28582a021a0a28582a0a28593814381903182a091a851a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_15_gram1560_run0 : Option (Grid 11) := box17503_15_gram1560_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1560_run0_eq : (box17503_15_gram1558_right.bind (run row17503Orientation.signs 8 0x53a8a321a28582a03210a28582a021a0a28582a0a28593814381903182a091a851a89384918484a14381a0818031)) = box17503_15_gram1560_run0 := by decide +kernel

private def box17503_15_gram1560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1560_run0.bind (run row17503Orientation.signs 8 0x53a8a321a28582a03210a28582a021a0a28582a0a28593814381903182a0))).map Grid.toRows)
private def box17503_15_gram1560_run8 : Option (Grid 11) := box17503_15_gram1560_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1560_run8_eq : (box17503_15_gram1560_run0.bind (run row17503Orientation.signs 8 0x53a8a321a28582a03210a28582a021a0a28582a0a28593814381903182a0)) = box17503_15_gram1560_run8 := by decide +kernel

private def box17503_15_gram1560_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1560_run8.bind (run row17503Orientation.signs 7 0x53a8a321a28582a03210a28582a0))).map Grid.toRows)
private def box17503_15_gram1560_run16 : Option (Grid 11) := box17503_15_gram1560_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1560_run16_eq : (box17503_15_gram1560_run8.bind (run row17503Orientation.signs 7 0x53a8a321a28582a03210a28582a0)) = box17503_15_gram1560_run16 := by decide +kernel

private theorem box17503_15_gram1560_run : box17503_15_gram1558_right.bind (run row17503Orientation.signs 23 0x53a8a321a28582a03210a28582a021a0a28582a0a28593814381903182a091a851a89384918484a14381a0818031) = box17503_15_gram1560_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x53a8a321a28582a03210a28582a021a0a28582a0a28593814381903182a091a851a89384918484a14381a0818031 box17503_15_gram1560_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x53a8a321a28582a03210a28582a021a0a28582a0a28593814381903182a0 box17503_15_gram1560_run8_eq (box17503_15_gram1560_run16_eq))

private def box17503_15_gram1560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1560_run16 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1560_left : Option (Grid 11) := box17503_15_gram1560_leftRows.map Grid.ofRows
private theorem box17503_15_gram1560_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1560_run16 0 0 1 10 (109005771662428) false = box17503_15_gram1560_left := by decide +kernel

private def box17503_15_gram1560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1560_run16 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1560_right : Option (Grid 11) := box17503_15_gram1560_rightRows.map Grid.ofRows
private theorem box17503_15_gram1560_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1560_run16 0 0 1 10 (109005771662428) true = box17503_15_gram1560_right := by decide +kernel

private def box17503_15_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1560_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918475a184a1a081))).map Grid.toRows)
private def box17503_15_gram1561_run0 : Option (Grid 11) := box17503_15_gram1561_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1561_run0_eq : (box17503_15_gram1560_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918475a184a1a081)) = box17503_15_gram1561_run0 := by decide +kernel

private def box17503_15_gram1561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1561_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_15_gram1561_run8 : Option (Grid 11) := box17503_15_gram1561_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1561_run8_eq : (box17503_15_gram1561_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_15_gram1561_run8 := by decide +kernel

private theorem box17503_15_gram1561_run : box17503_15_gram1560_left.bind (run row17503Orientation.signs 10 0x927697a192a1a981725121a0918475a184a1a081) = box17503_15_gram1561_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a1a981725121a0918475a184a1a081 box17503_15_gram1561_run0_eq (box17503_15_gram1561_run8_eq)

def box17503_15_gram1561 : Tree 11 := .close 10 0x927697a192a1a981725121a0918475a184a1a081
private theorem box17503_15_gram1561_checked : box17503_15_gram1561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1560_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1561_run (by decide +kernel)

private def box17503_15_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1560_right.bind (run row17503Orientation.signs 8 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a94395439762905297a192a1a981938143817251a32182a021a053a891a851a850a891849084954375a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1562_run0 : Option (Grid 11) := box17503_15_gram1562_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1562_run0_eq : (box17503_15_gram1560_right.bind (run row17503Orientation.signs 8 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a94395439762905297a192a1a981938143817251a32182a021a053a891a851a850a891849084954375a184a154a140a1a381a081)) = box17503_15_gram1562_run0 := by decide +kernel

private def box17503_15_gram1562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1562_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a94395439762905297a192a1a981938143817251a32182a021a053a891a851a850a89184))).map Grid.toRows)
private def box17503_15_gram1562_run8 : Option (Grid 11) := box17503_15_gram1562_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1562_run8_eq : (box17503_15_gram1562_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a94395439762905297a192a1a981938143817251a32182a021a053a891a851a850a89184)) = box17503_15_gram1562_run8 := by decide +kernel

private def box17503_15_gram1562_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1562_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a94395439762905297a192a1a981938143817251))).map Grid.toRows)
private def box17503_15_gram1562_run16 : Option (Grid 11) := box17503_15_gram1562_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1562_run16_eq : (box17503_15_gram1562_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a94395439762905297a192a1a981938143817251)) = box17503_15_gram1562_run16 := by decide +kernel

private def box17503_15_gram1562_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1562_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a9439543))).map Grid.toRows)
private def box17503_15_gram1562_run24 : Option (Grid 11) := box17503_15_gram1562_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1562_run24_eq : (box17503_15_gram1562_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a9439543)) = box17503_15_gram1562_run24 := by decide +kernel

private def box17503_15_gram1562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1562_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a271a921502121a0a290))).map Grid.toRows)
private def box17503_15_gram1562_run32 : Option (Grid 11) := box17503_15_gram1562_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1562_run32_eq : (box17503_15_gram1562_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a271a921502121a0a290)) = box17503_15_gram1562_run32 := by decide +kernel

private theorem box17503_15_gram1562_run : box17503_15_gram1560_right.bind (run row17503Orientation.signs 40 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a94395439762905297a192a1a981938143817251a32182a021a053a891a851a850a891849084954375a184a154a140a1a381a081) = box17503_15_gram1562_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a94395439762905297a192a1a981938143817251a32182a021a053a891a851a850a891849084954375a184a154a140a1a381a081 box17503_15_gram1562_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a94395439762905297a192a1a981938143817251a32182a021a053a891a851a850a89184 box17503_15_gram1562_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a94395439762905297a192a1a981938143817251 box17503_15_gram1562_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a9439543 box17503_15_gram1562_run24_eq (box17503_15_gram1562_run32_eq))))

def box17503_15_gram1562 : Tree 11 := .close 40 0x905292a190a1a271a921502121a0a290a94021a9409872969276a285a94395439762905297a192a1a981938143817251a32182a021a053a891a851a850a891849084954375a184a154a140a1a381a081
private theorem box17503_15_gram1562_checked : box17503_15_gram1562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1560_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1562_run (by decide +kernel)

def box17503_15_gram1560 : Tree 11 := .split 23 0x53a8a321a28582a03210a28582a021a0a28582a0a28593814381903182a091a851a89384918484a14381a0818031 1 10 (109005771662428) box17503_15_gram1561 box17503_15_gram1562
private theorem box17503_15_gram1560_checked : box17503_15_gram1560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1558_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1560_run box17503_15_gram1560_left_eq box17503_15_gram1560_right_eq box17503_15_gram1561_checked box17503_15_gram1562_checked

def box17503_15_gram1558 : Tree 11 := .split 3 0xa25191a851a8 1 8 (165292165390749) box17503_15_gram1559 box17503_15_gram1560
private theorem box17503_15_gram1558_checked : box17503_15_gram1558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1550_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1558_run box17503_15_gram1558_left_eq box17503_15_gram1558_right_eq box17503_15_gram1559_checked box17503_15_gram1560_checked

def box17503_15_gram1550 : Tree 11 := .split 0 0x0 8 10 (-90587810997658) box17503_15_gram1551 box17503_15_gram1558
theorem box17503_15_gram1550_checked : box17503_15_gram1550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1549_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1550_run box17503_15_gram1550_left_eq box17503_15_gram1550_right_eq box17503_15_gram1551_checked box17503_15_gram1558_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

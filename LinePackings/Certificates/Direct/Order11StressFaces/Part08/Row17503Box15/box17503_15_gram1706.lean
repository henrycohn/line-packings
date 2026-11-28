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
private theorem box17503_15_gram1706_run : box17503_15_gram1705_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1705_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1705_left

private def box17503_15_gram1706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1705_left 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram1706_left : Option (Grid 11) := box17503_15_gram1706_leftRows.map Grid.ofRows
private theorem box17503_15_gram1706_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1705_left 0 0 8 10 (-66030530111298) false = box17503_15_gram1706_left := by decide +kernel

private def box17503_15_gram1706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1705_left 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram1706_right : Option (Grid 11) := box17503_15_gram1706_rightRows.map Grid.ofRows
private theorem box17503_15_gram1706_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1705_left 0 0 8 10 (-66030530111298) true = box17503_15_gram1706_right := by decide +kernel

private def box17503_15_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1706_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_15_gram1707_run0 : Option (Grid 11) := box17503_15_gram1707_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1707_run0_eq : (box17503_15_gram1706_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_15_gram1707_run0 := by decide +kernel

private theorem box17503_15_gram1707_run : box17503_15_gram1706_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_15_gram1707_run0 :=
  box17503_15_gram1707_run0_eq

private def box17503_15_gram1707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1707_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram1707_left : Option (Grid 11) := box17503_15_gram1707_leftRows.map Grid.ofRows
private theorem box17503_15_gram1707_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1707_run0 0 0 1 8 (189161105121101) false = box17503_15_gram1707_left := by decide +kernel

private def box17503_15_gram1707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1707_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram1707_right : Option (Grid 11) := box17503_15_gram1707_rightRows.map Grid.ofRows
private theorem box17503_15_gram1707_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1707_run0 0 0 1 8 (189161105121101) true = box17503_15_gram1707_right := by decide +kernel

private def box17503_15_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1707_left.bind (run row17503Orientation.signs 6 0x903151a8918484a193818031))).map Grid.toRows)
private def box17503_15_gram1708_run0 : Option (Grid 11) := box17503_15_gram1708_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1708_run0_eq : (box17503_15_gram1707_left.bind (run row17503Orientation.signs 6 0x903151a8918484a193818031)) = box17503_15_gram1708_run0 := by decide +kernel

private theorem box17503_15_gram1708_run : box17503_15_gram1707_left.bind (run row17503Orientation.signs 6 0x903151a8918484a193818031) = box17503_15_gram1708_run0 :=
  box17503_15_gram1708_run0_eq

private def box17503_15_gram1708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1708_run0 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1708_left : Option (Grid 11) := box17503_15_gram1708_leftRows.map Grid.ofRows
private theorem box17503_15_gram1708_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1708_run0 0 0 1 10 (109005771662428) false = box17503_15_gram1708_left := by decide +kernel

private def box17503_15_gram1708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1708_run0 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1708_right : Option (Grid 11) := box17503_15_gram1708_rightRows.map Grid.ofRows
private theorem box17503_15_gram1708_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1708_run0 0 0 1 10 (109005771662428) true = box17503_15_gram1708_right := by decide +kernel

private def box17503_15_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1708_left.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276a28597a1725182a021a0a285a943954375a154a193814381a94182a053a851a850a89184908484a140a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram1709_run0 : Option (Grid 11) := box17503_15_gram1709_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1709_run0_eq : (box17503_15_gram1708_left.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276a28597a1725182a021a0a285a943954375a154a193814381a94182a053a851a850a89184908484a140a1a381a081a251)) = box17503_15_gram1709_run0 := by decide +kernel

private def box17503_15_gram1709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1709_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276a28597a1725182a021a0a285a943954375a154a193814381a94182a053a851a8))).map Grid.toRows)
private def box17503_15_gram1709_run8 : Option (Grid 11) := box17503_15_gram1709_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1709_run8_eq : (box17503_15_gram1709_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276a28597a1725182a021a0a285a943954375a154a193814381a94182a053a851a8)) = box17503_15_gram1709_run8 := by decide +kernel

private def box17503_15_gram1709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1709_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276a28597a1725182a021a0a285a9439543))).map Grid.toRows)
private def box17503_15_gram1709_run16 : Option (Grid 11) := box17503_15_gram1709_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1709_run16_eq : (box17503_15_gram1709_run8.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276a28597a1725182a021a0a285a9439543)) = box17503_15_gram1709_run16 := by decide +kernel

private def box17503_15_gram1709_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1709_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276))).map Grid.toRows)
private def box17503_15_gram1709_run24 : Option (Grid 11) := box17503_15_gram1709_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1709_run24_eq : (box17503_15_gram1709_run16.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276)) = box17503_15_gram1709_run24 := by decide +kernel

private def box17503_15_gram1709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1709_run24.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a290a9404098))).map Grid.toRows)
private def box17503_15_gram1709_run32 : Option (Grid 11) := box17503_15_gram1709_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1709_run32_eq : (box17503_15_gram1709_run24.bind (run row17503Orientation.signs 8 0xa092905292a190a1a041a290a9404098)) = box17503_15_gram1709_run32 := by decide +kernel

private theorem box17503_15_gram1709_run : box17503_15_gram1708_left.bind (run row17503Orientation.signs 40 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276a28597a1725182a021a0a285a943954375a154a193814381a94182a053a851a850a89184908484a140a1a381a081a251) = box17503_15_gram1709_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276a28597a1725182a021a0a285a943954375a154a193814381a94182a053a851a850a89184908484a140a1a381a081a251 box17503_15_gram1709_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276a28597a1725182a021a0a285a943954375a154a193814381a94182a053a851a8 box17503_15_gram1709_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276a28597a1725182a021a0a285a9439543 box17503_15_gram1709_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276 box17503_15_gram1709_run24_eq (box17503_15_gram1709_run32_eq))))

def box17503_15_gram1709 : Tree 11 := .close 40 0xa092905292a190a1a041a290a94040989276a285905292a1725182a021a09276a28597a1725182a021a0a285a943954375a154a193814381a94182a053a851a850a89184908484a140a1a381a081a251
private theorem box17503_15_gram1709_checked : box17503_15_gram1709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1708_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1709_run (by decide +kernel)

private def box17503_15_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1708_right.bind (run row17503Orientation.signs 8 0x7296927697a192a1725182a021a0a285a94382a093a8a285a943954382a093a8a285a94382a0a25121a0a28582a075a154a193814381a251215053a891a851a850a8918484a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram1710_run0 : Option (Grid 11) := box17503_15_gram1710_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1710_run0_eq : (box17503_15_gram1708_right.bind (run row17503Orientation.signs 8 0x7296927697a192a1725182a021a0a285a94382a093a8a285a943954382a093a8a285a94382a0a25121a0a28582a075a154a193814381a251215053a891a851a850a8918484a1a381a081a941)) = box17503_15_gram1710_run0 := by decide +kernel

private def box17503_15_gram1710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1710_run0.bind (run row17503Orientation.signs 8 0x7296927697a192a1725182a021a0a285a94382a093a8a285a943954382a093a8a285a94382a0a25121a0a28582a075a154a193814381a251215053a8))).map Grid.toRows)
private def box17503_15_gram1710_run8 : Option (Grid 11) := box17503_15_gram1710_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1710_run8_eq : (box17503_15_gram1710_run0.bind (run row17503Orientation.signs 8 0x7296927697a192a1725182a021a0a285a94382a093a8a285a943954382a093a8a285a94382a0a25121a0a28582a075a154a193814381a251215053a8)) = box17503_15_gram1710_run8 := by decide +kernel

private def box17503_15_gram1710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1710_run8.bind (run row17503Orientation.signs 8 0x7296927697a192a1725182a021a0a285a94382a093a8a285a943954382a093a8a285a94382a0a25121a0a285))).map Grid.toRows)
private def box17503_15_gram1710_run16 : Option (Grid 11) := box17503_15_gram1710_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1710_run16_eq : (box17503_15_gram1710_run8.bind (run row17503Orientation.signs 8 0x7296927697a192a1725182a021a0a285a94382a093a8a285a943954382a093a8a285a94382a0a25121a0a285)) = box17503_15_gram1710_run16 := by decide +kernel

private def box17503_15_gram1710_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1710_run16.bind (run row17503Orientation.signs 8 0x7296927697a192a1725182a021a0a285a94382a093a8a285a9439543))).map Grid.toRows)
private def box17503_15_gram1710_run24 : Option (Grid 11) := box17503_15_gram1710_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1710_run24_eq : (box17503_15_gram1710_run16.bind (run row17503Orientation.signs 8 0x7296927697a192a1725182a021a0a285a94382a093a8a285a9439543)) = box17503_15_gram1710_run24 := by decide +kernel

private def box17503_15_gram1710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1710_run24.bind (run row17503Orientation.signs 6 0x7296927697a192a1725182a0))).map Grid.toRows)
private def box17503_15_gram1710_run32 : Option (Grid 11) := box17503_15_gram1710_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1710_run32_eq : (box17503_15_gram1710_run24.bind (run row17503Orientation.signs 6 0x7296927697a192a1725182a0)) = box17503_15_gram1710_run32 := by decide +kernel

private theorem box17503_15_gram1710_run : box17503_15_gram1708_right.bind (run row17503Orientation.signs 38 0x7296927697a192a1725182a021a0a285a94382a093a8a285a943954382a093a8a285a94382a0a25121a0a28582a075a154a193814381a251215053a891a851a850a8918484a1a381a081a941) = box17503_15_gram1710_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x7296927697a192a1725182a021a0a285a94382a093a8a285a943954382a093a8a285a94382a0a25121a0a28582a075a154a193814381a251215053a891a851a850a8918484a1a381a081a941 box17503_15_gram1710_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x7296927697a192a1725182a021a0a285a94382a093a8a285a943954382a093a8a285a94382a0a25121a0a28582a075a154a193814381a251215053a8 box17503_15_gram1710_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x7296927697a192a1725182a021a0a285a94382a093a8a285a943954382a093a8a285a94382a0a25121a0a285 box17503_15_gram1710_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x7296927697a192a1725182a021a0a285a94382a093a8a285a9439543 box17503_15_gram1710_run24_eq (box17503_15_gram1710_run32_eq))))

private def box17503_15_gram1710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1710_run32 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1710_left : Option (Grid 11) := box17503_15_gram1710_leftRows.map Grid.ofRows
private theorem box17503_15_gram1710_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1710_run32 0 0 8 10 (-72169850332888) false = box17503_15_gram1710_left := by decide +kernel

private def box17503_15_gram1710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1710_run32 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1710_right : Option (Grid 11) := box17503_15_gram1710_rightRows.map Grid.ofRows
private theorem box17503_15_gram1710_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1710_run32 0 0 8 10 (-72169850332888) true = box17503_15_gram1710_right := by decide +kernel

private def box17503_15_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1710_left.bind (run row17503Orientation.signs 8 0x421040982197729692769762905297a192a142a1a2517251425121a095a891a851a850a8a2859184a94384a1a381a081))).map Grid.toRows)
private def box17503_15_gram1711_run0 : Option (Grid 11) := box17503_15_gram1711_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1711_run0_eq : (box17503_15_gram1710_left.bind (run row17503Orientation.signs 8 0x421040982197729692769762905297a192a142a1a2517251425121a095a891a851a850a8a2859184a94384a1a381a081)) = box17503_15_gram1711_run0 := by decide +kernel

private def box17503_15_gram1711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1711_run0.bind (run row17503Orientation.signs 8 0x421040982197729692769762905297a192a142a1a2517251425121a095a891a8))).map Grid.toRows)
private def box17503_15_gram1711_run8 : Option (Grid 11) := box17503_15_gram1711_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1711_run8_eq : (box17503_15_gram1711_run0.bind (run row17503Orientation.signs 8 0x421040982197729692769762905297a192a142a1a2517251425121a095a891a8)) = box17503_15_gram1711_run8 := by decide +kernel

private def box17503_15_gram1711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1711_run8.bind (run row17503Orientation.signs 8 0x421040982197729692769762905297a1))).map Grid.toRows)
private def box17503_15_gram1711_run16 : Option (Grid 11) := box17503_15_gram1711_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1711_run16_eq : (box17503_15_gram1711_run8.bind (run row17503Orientation.signs 8 0x421040982197729692769762905297a1)) = box17503_15_gram1711_run16 := by decide +kernel

private theorem box17503_15_gram1711_run : box17503_15_gram1710_left.bind (run row17503Orientation.signs 24 0x421040982197729692769762905297a192a142a1a2517251425121a095a891a851a850a8a2859184a94384a1a381a081) = box17503_15_gram1711_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x421040982197729692769762905297a192a142a1a2517251425121a095a891a851a850a8a2859184a94384a1a381a081 box17503_15_gram1711_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x421040982197729692769762905297a192a142a1a2517251425121a095a891a8 box17503_15_gram1711_run8_eq (box17503_15_gram1711_run16_eq))

def box17503_15_gram1711 : Tree 11 := .close 24 0x421040982197729692769762905297a192a142a1a2517251425121a095a891a851a850a8a2859184a94384a1a381a081
private theorem box17503_15_gram1711_checked : box17503_15_gram1711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1710_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1711_run (by decide +kernel)

private def box17503_15_gram1712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1710_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1725182a021a051a8a2859184a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1712_run0 : Option (Grid 11) := box17503_15_gram1712_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1712_run0_eq : (box17503_15_gram1710_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1725182a021a051a8a2859184a94384a1a381a08182a0)) = box17503_15_gram1712_run0 := by decide +kernel

private def box17503_15_gram1712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1712_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1725182a021a0))).map Grid.toRows)
private def box17503_15_gram1712_run8 : Option (Grid 11) := box17503_15_gram1712_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1712_run8_eq : (box17503_15_gram1712_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1725182a021a0)) = box17503_15_gram1712_run8 := by decide +kernel

private def box17503_15_gram1712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1712_run8.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_15_gram1712_run16 : Option (Grid 11) := box17503_15_gram1712_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1712_run16_eq : (box17503_15_gram1712_run8.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_15_gram1712_run16 := by decide +kernel

private theorem box17503_15_gram1712_run : box17503_15_gram1710_right.bind (run row17503Orientation.signs 19 0x21a7219772969276a285976297a192a1725182a021a051a8a2859184a94384a1a381a08182a0) = box17503_15_gram1712_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a285976297a192a1725182a021a051a8a2859184a94384a1a381a08182a0 box17503_15_gram1712_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a285976297a192a1725182a021a0 box17503_15_gram1712_run8_eq (box17503_15_gram1712_run16_eq))

def box17503_15_gram1712 : Tree 11 := .close 19 0x21a7219772969276a285976297a192a1725182a021a051a8a2859184a94384a1a381a08182a0
private theorem box17503_15_gram1712_checked : box17503_15_gram1712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1710_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1712_run (by decide +kernel)

def box17503_15_gram1710 : Tree 11 := .split 38 0x7296927697a192a1725182a021a0a285a94382a093a8a285a943954382a093a8a285a94382a0a25121a0a28582a075a154a193814381a251215053a891a851a850a8918484a1a381a081a941 8 10 (-72169850332888) box17503_15_gram1711 box17503_15_gram1712
private theorem box17503_15_gram1710_checked : box17503_15_gram1710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1708_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1710_run box17503_15_gram1710_left_eq box17503_15_gram1710_right_eq box17503_15_gram1711_checked box17503_15_gram1712_checked

def box17503_15_gram1708 : Tree 11 := .split 6 0x903151a8918484a193818031 1 10 (109005771662428) box17503_15_gram1709 box17503_15_gram1710
private theorem box17503_15_gram1708_checked : box17503_15_gram1708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1707_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1708_run box17503_15_gram1708_left_eq box17503_15_gram1708_right_eq box17503_15_gram1709_checked box17503_15_gram1710_checked

private def box17503_15_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1707_right.bind (run row17503Orientation.signs 5 0x9031a083a38193818031))).map Grid.toRows)
private def box17503_15_gram1713_run0 : Option (Grid 11) := box17503_15_gram1713_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1713_run0_eq : (box17503_15_gram1707_right.bind (run row17503Orientation.signs 5 0x9031a083a38193818031)) = box17503_15_gram1713_run0 := by decide +kernel

private theorem box17503_15_gram1713_run : box17503_15_gram1707_right.bind (run row17503Orientation.signs 5 0x9031a083a38193818031) = box17503_15_gram1713_run0 :=
  box17503_15_gram1713_run0_eq

private def box17503_15_gram1713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1713_run0 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1713_left : Option (Grid 11) := box17503_15_gram1713_leftRows.map Grid.ofRows
private theorem box17503_15_gram1713_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1713_run0 0 0 1 10 (109005771662428) false = box17503_15_gram1713_left := by decide +kernel

private def box17503_15_gram1713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1713_run0 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1713_right : Option (Grid 11) := box17503_15_gram1713_rightRows.map Grid.ofRows
private theorem box17503_15_gram1713_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1713_run0 0 0 1 10 (109005771662428) true = box17503_15_gram1713_right := by decide +kernel

private def box17503_15_gram1714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1713_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a075a1a251215051a850a887a3a381a081))).map Grid.toRows)
private def box17503_15_gram1714_run0 : Option (Grid 11) := box17503_15_gram1714_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1714_run0_eq : (box17503_15_gram1713_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a075a1a251215051a850a887a3a381a081)) = box17503_15_gram1714_run0 := by decide +kernel

private def box17503_15_gram1714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1714_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_15_gram1714_run8 : Option (Grid 11) := box17503_15_gram1714_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1714_run8_eq : (box17503_15_gram1714_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0)) = box17503_15_gram1714_run8 := by decide +kernel

private theorem box17503_15_gram1714_run : box17503_15_gram1713_left.bind (run row17503Orientation.signs 16 0xa25121a0a25121a0a25121a0a25121a075a1a251215051a850a887a3a381a081) = box17503_15_gram1714_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25121a0a25121a0a25121a0a25121a075a1a251215051a850a887a3a381a081 box17503_15_gram1714_run0_eq (box17503_15_gram1714_run8_eq)

private def box17503_15_gram1714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1714_run8 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1714_left : Option (Grid 11) := box17503_15_gram1714_leftRows.map Grid.ofRows
private theorem box17503_15_gram1714_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1714_run8 0 0 8 10 (-72169850332888) false = box17503_15_gram1714_left := by decide +kernel

private def box17503_15_gram1714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1714_run8 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1714_right : Option (Grid 11) := box17503_15_gram1714_rightRows.map Grid.ofRows
private theorem box17503_15_gram1714_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1714_run8 0 0 8 10 (-72169850332888) true = box17503_15_gram1714_right := by decide +kernel

private def box17503_15_gram1715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1714_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a19276a2517251425121a0321097a893a897a175a154a14381a251a94121a091a851a8918487a184a1a381a081))).map Grid.toRows)
private def box17503_15_gram1715_run0 : Option (Grid 11) := box17503_15_gram1715_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1715_run0_eq : (box17503_15_gram1714_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a19276a2517251425121a0321097a893a897a175a154a14381a251a94121a091a851a8918487a184a1a381a081)) = box17503_15_gram1715_run0 := by decide +kernel

private def box17503_15_gram1715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1715_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a19276a2517251425121a0321097a893a897a175a154a14381a251a941))).map Grid.toRows)
private def box17503_15_gram1715_run8 : Option (Grid 11) := box17503_15_gram1715_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1715_run8_eq : (box17503_15_gram1715_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a19276a2517251425121a0321097a893a897a175a154a14381a251a941)) = box17503_15_gram1715_run8 := by decide +kernel

private def box17503_15_gram1715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1715_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a19276a2517251425121a03210))).map Grid.toRows)
private def box17503_15_gram1715_run16 : Option (Grid 11) := box17503_15_gram1715_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1715_run16_eq : (box17503_15_gram1715_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a19276a2517251425121a03210)) = box17503_15_gram1715_run16 := by decide +kernel

private def box17503_15_gram1715_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1715_run16.bind (run row17503Orientation.signs 3 0x321021a43294))).map Grid.toRows)
private def box17503_15_gram1715_run24 : Option (Grid 11) := box17503_15_gram1715_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1715_run24_eq : (box17503_15_gram1715_run16.bind (run row17503Orientation.signs 3 0x321021a43294)) = box17503_15_gram1715_run24 := by decide +kernel

private theorem box17503_15_gram1715_run : box17503_15_gram1714_left.bind (run row17503Orientation.signs 27 0x321021a43294429392a19276a2517251425121a0321097a893a897a175a154a14381a251a94121a091a851a8918487a184a1a381a081) = box17503_15_gram1715_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321021a43294429392a19276a2517251425121a0321097a893a897a175a154a14381a251a94121a091a851a8918487a184a1a381a081 box17503_15_gram1715_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a43294429392a19276a2517251425121a0321097a893a897a175a154a14381a251a941 box17503_15_gram1715_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a43294429392a19276a2517251425121a03210 box17503_15_gram1715_run16_eq (box17503_15_gram1715_run24_eq)))

def box17503_15_gram1715 : Tree 11 := .close 27 0x321021a43294429392a19276a2517251425121a0321097a893a897a175a154a14381a251a94121a091a851a8918487a184a1a381a081
private theorem box17503_15_gram1715_checked : box17503_15_gram1715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1714_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1715_run (by decide +kernel)

private def box17503_15_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1714_right.bind (run row17503Orientation.signs 8 0x709370929762905292a1a271a2517251502121a093a872969276954397a175a154a192a14381a2517251a94121a095a853a891a851a850a89184908484a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1716_run0 : Option (Grid 11) := box17503_15_gram1716_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1716_run0_eq : (box17503_15_gram1714_right.bind (run row17503Orientation.signs 8 0x709370929762905292a1a271a2517251502121a093a872969276954397a175a154a192a14381a2517251a94121a095a853a891a851a850a89184908484a140a1a381a081a25121a0)) = box17503_15_gram1716_run0 := by decide +kernel

private def box17503_15_gram1716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1716_run0.bind (run row17503Orientation.signs 8 0x709370929762905292a1a271a2517251502121a093a872969276954397a175a154a192a14381a2517251a94121a095a853a891a851a850a8))).map Grid.toRows)
private def box17503_15_gram1716_run8 : Option (Grid 11) := box17503_15_gram1716_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1716_run8_eq : (box17503_15_gram1716_run0.bind (run row17503Orientation.signs 8 0x709370929762905292a1a271a2517251502121a093a872969276954397a175a154a192a14381a2517251a94121a095a853a891a851a850a8)) = box17503_15_gram1716_run8 := by decide +kernel

private def box17503_15_gram1716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1716_run8.bind (run row17503Orientation.signs 8 0x709370929762905292a1a271a2517251502121a093a872969276954397a175a154a192a14381a251))).map Grid.toRows)
private def box17503_15_gram1716_run16 : Option (Grid 11) := box17503_15_gram1716_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1716_run16_eq : (box17503_15_gram1716_run8.bind (run row17503Orientation.signs 8 0x709370929762905292a1a271a2517251502121a093a872969276954397a175a154a192a14381a251)) = box17503_15_gram1716_run16 := by decide +kernel

private def box17503_15_gram1716_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1716_run16.bind (run row17503Orientation.signs 8 0x709370929762905292a1a271a2517251502121a093a87296))).map Grid.toRows)
private def box17503_15_gram1716_run24 : Option (Grid 11) := box17503_15_gram1716_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1716_run24_eq : (box17503_15_gram1716_run16.bind (run row17503Orientation.signs 8 0x709370929762905292a1a271a2517251502121a093a87296)) = box17503_15_gram1716_run24 := by decide +kernel

private def box17503_15_gram1716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1716_run24.bind (run row17503Orientation.signs 4 0x7093709297629052))).map Grid.toRows)
private def box17503_15_gram1716_run32 : Option (Grid 11) := box17503_15_gram1716_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1716_run32_eq : (box17503_15_gram1716_run24.bind (run row17503Orientation.signs 4 0x7093709297629052)) = box17503_15_gram1716_run32 := by decide +kernel

private theorem box17503_15_gram1716_run : box17503_15_gram1714_right.bind (run row17503Orientation.signs 36 0x709370929762905292a1a271a2517251502121a093a872969276954397a175a154a192a14381a2517251a94121a095a853a891a851a850a89184908484a140a1a381a081a25121a0) = box17503_15_gram1716_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x709370929762905292a1a271a2517251502121a093a872969276954397a175a154a192a14381a2517251a94121a095a853a891a851a850a89184908484a140a1a381a081a25121a0 box17503_15_gram1716_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x709370929762905292a1a271a2517251502121a093a872969276954397a175a154a192a14381a2517251a94121a095a853a891a851a850a8 box17503_15_gram1716_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x709370929762905292a1a271a2517251502121a093a872969276954397a175a154a192a14381a251 box17503_15_gram1716_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x709370929762905292a1a271a2517251502121a093a87296 box17503_15_gram1716_run24_eq (box17503_15_gram1716_run32_eq))))

def box17503_15_gram1716 : Tree 11 := .close 36 0x709370929762905292a1a271a2517251502121a093a872969276954397a175a154a192a14381a2517251a94121a095a853a891a851a850a89184908484a140a1a381a081a25121a0
private theorem box17503_15_gram1716_checked : box17503_15_gram1716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1714_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1716_run (by decide +kernel)

def box17503_15_gram1714 : Tree 11 := .split 16 0xa25121a0a25121a0a25121a0a25121a075a1a251215051a850a887a3a381a081 8 10 (-72169850332888) box17503_15_gram1715 box17503_15_gram1716
private theorem box17503_15_gram1714_checked : box17503_15_gram1714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1713_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1714_run box17503_15_gram1714_left_eq box17503_15_gram1714_right_eq box17503_15_gram1715_checked box17503_15_gram1716_checked

private theorem box17503_15_gram1717_run : box17503_15_gram1713_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1713_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1713_right

private def box17503_15_gram1717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1713_right 0 0 8 10 (-72169850332888) false).map Grid.toRows)
private def box17503_15_gram1717_left : Option (Grid 11) := box17503_15_gram1717_leftRows.map Grid.ofRows
private theorem box17503_15_gram1717_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1713_right 0 0 8 10 (-72169850332888) false = box17503_15_gram1717_left := by decide +kernel

private def box17503_15_gram1717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1713_right 0 0 8 10 (-72169850332888) true).map Grid.toRows)
private def box17503_15_gram1717_right : Option (Grid 11) := box17503_15_gram1717_rightRows.map Grid.ofRows
private theorem box17503_15_gram1717_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1713_right 0 0 8 10 (-72169850332888) true = box17503_15_gram1717_right := by decide +kernel

private def box17503_15_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1717_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a875a154a1a251a94191a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram1718_run0 : Option (Grid 11) := box17503_15_gram1718_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1718_run0_eq : (box17503_15_gram1717_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a875a154a1a251a94191a851a8918484a1a381a081)) = box17503_15_gram1718_run0 := by decide +kernel

private def box17503_15_gram1718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1718_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a875a154a1))).map Grid.toRows)
private def box17503_15_gram1718_run8 : Option (Grid 11) := box17503_15_gram1718_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1718_run8_eq : (box17503_15_gram1718_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a875a154a1)) = box17503_15_gram1718_run8 := by decide +kernel

private def box17503_15_gram1718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1718_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_15_gram1718_run16 : Option (Grid 11) := box17503_15_gram1718_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1718_run16_eq : (box17503_15_gram1718_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_15_gram1718_run16 := by decide +kernel

private theorem box17503_15_gram1718_run : box17503_15_gram1717_left.bind (run row17503Orientation.signs 17 0xa25121a0a25121a0a25121a093a875a154a1a251a94191a851a8918484a1a381a081) = box17503_15_gram1718_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa25121a0a25121a0a25121a093a875a154a1a251a94191a851a8918484a1a381a081 box17503_15_gram1718_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a0a25121a093a875a154a1 box17503_15_gram1718_run8_eq (box17503_15_gram1718_run16_eq))

private def box17503_15_gram1718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1718_run16 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1718_left : Option (Grid 11) := box17503_15_gram1718_leftRows.map Grid.ofRows
private theorem box17503_15_gram1718_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1718_run16 0 0 1 8 (195128340053689) false = box17503_15_gram1718_left := by decide +kernel

private def box17503_15_gram1718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1718_run16 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1718_right : Option (Grid 11) := box17503_15_gram1718_rightRows.map Grid.ofRows
private theorem box17503_15_gram1718_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1718_run16 0 0 1 8 (195128340053689) true = box17503_15_gram1718_right := by decide +kernel

private def box17503_15_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1718_left.bind (run row17503Orientation.signs 8 0x905292a190a1a25150212130321032a995a893a851a850a89276918497a3a943954384a1a3814381a081725121a0))).map Grid.toRows)
private def box17503_15_gram1719_run0 : Option (Grid 11) := box17503_15_gram1719_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1719_run0_eq : (box17503_15_gram1718_left.bind (run row17503Orientation.signs 8 0x905292a190a1a25150212130321032a995a893a851a850a89276918497a3a943954384a1a3814381a081725121a0)) = box17503_15_gram1719_run0 := by decide +kernel

private def box17503_15_gram1719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1719_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a25150212130321032a995a893a851a850a89276918497a3))).map Grid.toRows)
private def box17503_15_gram1719_run8 : Option (Grid 11) := box17503_15_gram1719_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1719_run8_eq : (box17503_15_gram1719_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a25150212130321032a995a893a851a850a89276918497a3)) = box17503_15_gram1719_run8 := by decide +kernel

private def box17503_15_gram1719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1719_run8.bind (run row17503Orientation.signs 7 0x905292a190a1a251502121303210))).map Grid.toRows)
private def box17503_15_gram1719_run16 : Option (Grid 11) := box17503_15_gram1719_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1719_run16_eq : (box17503_15_gram1719_run8.bind (run row17503Orientation.signs 7 0x905292a190a1a251502121303210)) = box17503_15_gram1719_run16 := by decide +kernel

private theorem box17503_15_gram1719_run : box17503_15_gram1718_left.bind (run row17503Orientation.signs 23 0x905292a190a1a25150212130321032a995a893a851a850a89276918497a3a943954384a1a3814381a081725121a0) = box17503_15_gram1719_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905292a190a1a25150212130321032a995a893a851a850a89276918497a3a943954384a1a3814381a081725121a0 box17503_15_gram1719_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a190a1a25150212130321032a995a893a851a850a89276918497a3 box17503_15_gram1719_run8_eq (box17503_15_gram1719_run16_eq))

def box17503_15_gram1719 : Tree 11 := .close 23 0x905292a190a1a25150212130321032a995a893a851a850a89276918497a3a943954384a1a3814381a081725121a0
private theorem box17503_15_gram1719_checked : box17503_15_gram1719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1718_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1719_run (by decide +kernel)

private def box17503_15_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1718_right.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a8918487a3a94387a184a1a3814381a081))).map Grid.toRows)
private def box17503_15_gram1720_run0 : Option (Grid 11) := box17503_15_gram1720_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1720_run0_eq : (box17503_15_gram1718_right.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a8918487a3a94387a184a1a3814381a081)) = box17503_15_gram1720_run0 := by decide +kernel

private def box17503_15_gram1720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1720_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a8))).map Grid.toRows)
private def box17503_15_gram1720_run8 : Option (Grid 11) := box17503_15_gram1720_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1720_run8_eq : (box17503_15_gram1720_run0.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a8)) = box17503_15_gram1720_run8 := by decide +kernel

private theorem box17503_15_gram1720_run : box17503_15_gram1718_right.bind (run row17503Orientation.signs 16 0x927692a1a251725121a097a875a851a8918487a3a94387a184a1a3814381a081) = box17503_15_gram1720_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927692a1a251725121a097a875a851a8918487a3a94387a184a1a3814381a081 box17503_15_gram1720_run0_eq (box17503_15_gram1720_run8_eq)

def box17503_15_gram1720 : Tree 11 := .close 16 0x927692a1a251725121a097a875a851a8918487a3a94387a184a1a3814381a081
private theorem box17503_15_gram1720_checked : box17503_15_gram1720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1718_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1720_run (by decide +kernel)

def box17503_15_gram1718 : Tree 11 := .split 17 0xa25121a0a25121a0a25121a093a875a154a1a251a94191a851a8918484a1a381a081 1 8 (195128340053689) box17503_15_gram1719 box17503_15_gram1720
private theorem box17503_15_gram1718_checked : box17503_15_gram1718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1717_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1718_run box17503_15_gram1718_left_eq box17503_15_gram1718_right_eq box17503_15_gram1719_checked box17503_15_gram1720_checked

private def box17503_15_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1717_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a875a1a251a94191a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram1721_run0 : Option (Grid 11) := box17503_15_gram1721_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1721_run0_eq : (box17503_15_gram1717_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a875a1a251a94191a851a8918484a1a381a081)) = box17503_15_gram1721_run0 := by decide +kernel

private def box17503_15_gram1721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1721_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a093a875a1))).map Grid.toRows)
private def box17503_15_gram1721_run8 : Option (Grid 11) := box17503_15_gram1721_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1721_run8_eq : (box17503_15_gram1721_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a093a875a1)) = box17503_15_gram1721_run8 := by decide +kernel

private theorem box17503_15_gram1721_run : box17503_15_gram1717_right.bind (run row17503Orientation.signs 14 0xa25121a0a25121a093a875a1a251a94191a851a8918484a1a381a081) = box17503_15_gram1721_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121a0a25121a093a875a1a251a94191a851a8918484a1a381a081 box17503_15_gram1721_run0_eq (box17503_15_gram1721_run8_eq)

private def box17503_15_gram1721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1721_run8 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram1721_left : Option (Grid 11) := box17503_15_gram1721_leftRows.map Grid.ofRows
private theorem box17503_15_gram1721_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1721_run8 0 0 1 8 (195128340053689) false = box17503_15_gram1721_left := by decide +kernel

private def box17503_15_gram1721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1721_run8 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram1721_right : Option (Grid 11) := box17503_15_gram1721_rightRows.map Grid.ofRows
private theorem box17503_15_gram1721_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1721_run8 0 0 1 8 (195128340053689) true = box17503_15_gram1721_right := by decide +kernel

private def box17503_15_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1721_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a943a3814381a251725121a0))).map Grid.toRows)
private def box17503_15_gram1722_run0 : Option (Grid 11) := box17503_15_gram1722_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1722_run0_eq : (box17503_15_gram1721_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a943a3814381a251725121a0)) = box17503_15_gram1722_run0 := by decide +kernel

private def box17503_15_gram1722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1722_run0.bind (run row17503Orientation.signs 5 0x321032a921a993a89276))).map Grid.toRows)
private def box17503_15_gram1722_run8 : Option (Grid 11) := box17503_15_gram1722_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1722_run8_eq : (box17503_15_gram1722_run0.bind (run row17503Orientation.signs 5 0x321032a921a993a89276)) = box17503_15_gram1722_run8 := by decide +kernel

private theorem box17503_15_gram1722_run : box17503_15_gram1721_left.bind (run row17503Orientation.signs 13 0x321032a921a993a89276918497a3a943a3814381a251725121a0) = box17503_15_gram1722_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x321032a921a993a89276918497a3a943a3814381a251725121a0 box17503_15_gram1722_run0_eq (box17503_15_gram1722_run8_eq)

def box17503_15_gram1722 : Tree 11 := .close 13 0x321032a921a993a89276918497a3a943a3814381a251725121a0
private theorem box17503_15_gram1722_checked : box17503_15_gram1722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1721_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1722_run (by decide +kernel)

private def box17503_15_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1721_right.bind (run row17503Orientation.signs 8 0x312032a921a993a89276918497a3a94384a1a3814381a251725121a0))).map Grid.toRows)
private def box17503_15_gram1723_run0 : Option (Grid 11) := box17503_15_gram1723_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1723_run0_eq : (box17503_15_gram1721_right.bind (run row17503Orientation.signs 8 0x312032a921a993a89276918497a3a94384a1a3814381a251725121a0)) = box17503_15_gram1723_run0 := by decide +kernel

private def box17503_15_gram1723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1723_run0.bind (run row17503Orientation.signs 6 0x312032a921a993a892769184))).map Grid.toRows)
private def box17503_15_gram1723_run8 : Option (Grid 11) := box17503_15_gram1723_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1723_run8_eq : (box17503_15_gram1723_run0.bind (run row17503Orientation.signs 6 0x312032a921a993a892769184)) = box17503_15_gram1723_run8 := by decide +kernel

private theorem box17503_15_gram1723_run : box17503_15_gram1721_right.bind (run row17503Orientation.signs 14 0x312032a921a993a89276918497a3a94384a1a3814381a251725121a0) = box17503_15_gram1723_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x312032a921a993a89276918497a3a94384a1a3814381a251725121a0 box17503_15_gram1723_run0_eq (box17503_15_gram1723_run8_eq)

def box17503_15_gram1723 : Tree 11 := .close 14 0x312032a921a993a89276918497a3a94384a1a3814381a251725121a0
private theorem box17503_15_gram1723_checked : box17503_15_gram1723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1721_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1723_run (by decide +kernel)

def box17503_15_gram1721 : Tree 11 := .split 14 0xa25121a0a25121a093a875a1a251a94191a851a8918484a1a381a081 1 8 (195128340053689) box17503_15_gram1722 box17503_15_gram1723
private theorem box17503_15_gram1721_checked : box17503_15_gram1721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1717_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1721_run box17503_15_gram1721_left_eq box17503_15_gram1721_right_eq box17503_15_gram1722_checked box17503_15_gram1723_checked

def box17503_15_gram1717 : Tree 11 := .split 0 0x0 8 10 (-72169850332888) box17503_15_gram1718 box17503_15_gram1721
private theorem box17503_15_gram1717_checked : box17503_15_gram1717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1713_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1717_run box17503_15_gram1717_left_eq box17503_15_gram1717_right_eq box17503_15_gram1718_checked box17503_15_gram1721_checked

def box17503_15_gram1713 : Tree 11 := .split 5 0x9031a083a38193818031 1 10 (109005771662428) box17503_15_gram1714 box17503_15_gram1717
private theorem box17503_15_gram1713_checked : box17503_15_gram1713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1707_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1713_run box17503_15_gram1713_left_eq box17503_15_gram1713_right_eq box17503_15_gram1714_checked box17503_15_gram1717_checked

def box17503_15_gram1707 : Tree 11 := .split 1 0x91a8 1 8 (189161105121101) box17503_15_gram1708 box17503_15_gram1713
private theorem box17503_15_gram1707_checked : box17503_15_gram1707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1706_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1707_run box17503_15_gram1707_left_eq box17503_15_gram1707_right_eq box17503_15_gram1708_checked box17503_15_gram1713_checked

private def box17503_15_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1706_right.bind (run row17503Orientation.signs 5 0x745187a575a154a151a8))).map Grid.toRows)
private def box17503_15_gram1724_run0 : Option (Grid 11) := box17503_15_gram1724_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1724_run0_eq : (box17503_15_gram1706_right.bind (run row17503Orientation.signs 5 0x745187a575a154a151a8)) = box17503_15_gram1724_run0 := by decide +kernel

private theorem box17503_15_gram1724_run : box17503_15_gram1706_right.bind (run row17503Orientation.signs 5 0x745187a575a154a151a8) = box17503_15_gram1724_run0 :=
  box17503_15_gram1724_run0_eq

private def box17503_15_gram1724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1724_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram1724_left : Option (Grid 11) := box17503_15_gram1724_leftRows.map Grid.ofRows
private theorem box17503_15_gram1724_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1724_run0 0 0 1 8 (189161105121101) false = box17503_15_gram1724_left := by decide +kernel

private def box17503_15_gram1724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1724_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram1724_right : Option (Grid 11) := box17503_15_gram1724_rightRows.map Grid.ofRows
private theorem box17503_15_gram1724_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1724_run0 0 0 1 8 (189161105121101) true = box17503_15_gram1724_right := by decide +kernel

private def box17503_15_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1724_left.bind (run row17503Orientation.signs 4 0x90a440a1a0818031))).map Grid.toRows)
private def box17503_15_gram1725_run0 : Option (Grid 11) := box17503_15_gram1725_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1725_run0_eq : (box17503_15_gram1724_left.bind (run row17503Orientation.signs 4 0x90a440a1a0818031)) = box17503_15_gram1725_run0 := by decide +kernel

private theorem box17503_15_gram1725_run : box17503_15_gram1724_left.bind (run row17503Orientation.signs 4 0x90a440a1a0818031) = box17503_15_gram1725_run0 :=
  box17503_15_gram1725_run0_eq

private def box17503_15_gram1725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1725_run0 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1725_left : Option (Grid 11) := box17503_15_gram1725_leftRows.map Grid.ofRows
private theorem box17503_15_gram1725_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1725_run0 0 0 1 10 (109005771662428) false = box17503_15_gram1725_left := by decide +kernel

private def box17503_15_gram1725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1725_run0 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1725_right : Option (Grid 11) := box17503_15_gram1725_rightRows.map Grid.ofRows
private theorem box17503_15_gram1725_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1725_run0 0 0 1 10 (109005771662428) true = box17503_15_gram1725_right := by decide +kernel

private def box17503_15_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1725_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a075a14381a251215051a850a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram1726_run0 : Option (Grid 11) := box17503_15_gram1726_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1726_run0_eq : (box17503_15_gram1725_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a075a14381a251215051a850a8918484a1a081)) = box17503_15_gram1726_run0 := by decide +kernel

private def box17503_15_gram1726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1726_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a075a1))).map Grid.toRows)
private def box17503_15_gram1726_run8 : Option (Grid 11) := box17503_15_gram1726_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1726_run8_eq : (box17503_15_gram1726_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a075a1)) = box17503_15_gram1726_run8 := by decide +kernel

private def box17503_15_gram1726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1726_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_15_gram1726_run16 : Option (Grid 11) := box17503_15_gram1726_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1726_run16_eq : (box17503_15_gram1726_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a285)) = box17503_15_gram1726_run16 := by decide +kernel

private def box17503_15_gram1726_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1726_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a28591839381))).map Grid.toRows)
private def box17503_15_gram1726_run24 : Option (Grid 11) := box17503_15_gram1726_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1726_run24_eq : (box17503_15_gram1726_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a28591839381)) = box17503_15_gram1726_run24 := by decide +kernel

private def box17503_15_gram1726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1726_run24.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28591839381))).map Grid.toRows)
private def box17503_15_gram1726_run32 : Option (Grid 11) := box17503_15_gram1726_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1726_run32_eq : (box17503_15_gram1726_run24.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28591839381)) = box17503_15_gram1726_run32 := by decide +kernel

private theorem box17503_15_gram1726_run : box17503_15_gram1725_left.bind (run row17503Orientation.signs 39 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a075a14381a251215051a850a8918484a1a081) = box17503_15_gram1726_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a075a14381a251215051a850a8918484a1a081 box17503_15_gram1726_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a075a1 box17503_15_gram1726_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a285 box17503_15_gram1726_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a28591839381 box17503_15_gram1726_run24_eq (box17503_15_gram1726_run32_eq))))

private def box17503_15_gram1726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1726_run32 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram1726_left : Option (Grid 11) := box17503_15_gram1726_leftRows.map Grid.ofRows
private theorem box17503_15_gram1726_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1726_run32 0 0 8 10 (-59891209889708) false = box17503_15_gram1726_left := by decide +kernel

private def box17503_15_gram1726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1726_run32 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram1726_right : Option (Grid 11) := box17503_15_gram1726_rightRows.map Grid.ofRows
private theorem box17503_15_gram1726_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1726_run32 0 0 8 10 (-59891209889708) true = box17503_15_gram1726_right := by decide +kernel

private def box17503_15_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1726_left.bind (run row17503Orientation.signs 8 0x21a991a821a772969276a285918497a184a192a1a981725182a021a0))).map Grid.toRows)
private def box17503_15_gram1727_run0 : Option (Grid 11) := box17503_15_gram1727_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1727_run0_eq : (box17503_15_gram1726_left.bind (run row17503Orientation.signs 8 0x21a991a821a772969276a285918497a184a192a1a981725182a021a0)) = box17503_15_gram1727_run0 := by decide +kernel

private def box17503_15_gram1727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1727_run0.bind (run row17503Orientation.signs 6 0x21a991a821a772969276a285))).map Grid.toRows)
private def box17503_15_gram1727_run8 : Option (Grid 11) := box17503_15_gram1727_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1727_run8_eq : (box17503_15_gram1727_run0.bind (run row17503Orientation.signs 6 0x21a991a821a772969276a285)) = box17503_15_gram1727_run8 := by decide +kernel

private theorem box17503_15_gram1727_run : box17503_15_gram1726_left.bind (run row17503Orientation.signs 14 0x21a991a821a772969276a285918497a184a192a1a981725182a021a0) = box17503_15_gram1727_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a991a821a772969276a285918497a184a192a1a981725182a021a0 box17503_15_gram1727_run0_eq (box17503_15_gram1727_run8_eq)

def box17503_15_gram1727 : Tree 11 := .close 14 0x21a991a821a772969276a285918497a184a192a1a981725182a021a0
private theorem box17503_15_gram1727_checked : box17503_15_gram1727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1726_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1727_run (by decide +kernel)

private def box17503_15_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1726_right.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981725121a053a851a8918484a1a381))).map Grid.toRows)
private def box17503_15_gram1728_run0 : Option (Grid 11) := box17503_15_gram1728_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1728_run0_eq : (box17503_15_gram1726_right.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981725121a053a851a8918484a1a381)) = box17503_15_gram1728_run0 := by decide +kernel

private def box17503_15_gram1728_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1728_run0.bind (run row17503Orientation.signs 5 0x92769285954397a154a1))).map Grid.toRows)
private def box17503_15_gram1728_run8 : Option (Grid 11) := box17503_15_gram1728_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1728_run8_eq : (box17503_15_gram1728_run0.bind (run row17503Orientation.signs 5 0x92769285954397a154a1)) = box17503_15_gram1728_run8 := by decide +kernel

private theorem box17503_15_gram1728_run : box17503_15_gram1726_right.bind (run row17503Orientation.signs 13 0x92769285954397a154a1a981725121a053a851a8918484a1a381) = box17503_15_gram1728_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x92769285954397a154a1a981725121a053a851a8918484a1a381 box17503_15_gram1728_run0_eq (box17503_15_gram1728_run8_eq)

def box17503_15_gram1728 : Tree 11 := .close 13 0x92769285954397a154a1a981725121a053a851a8918484a1a381
private theorem box17503_15_gram1728_checked : box17503_15_gram1728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1726_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1728_run (by decide +kernel)

def box17503_15_gram1726 : Tree 11 := .split 39 0xa28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a075a14381a251215051a850a8918484a1a081 8 10 (-59891209889708) box17503_15_gram1727 box17503_15_gram1728
private theorem box17503_15_gram1726_checked : box17503_15_gram1726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1725_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1726_run box17503_15_gram1726_left_eq box17503_15_gram1726_right_eq box17503_15_gram1727_checked box17503_15_gram1728_checked

private def box17503_15_gram1729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1725_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0954375a154a1a98193814381a251215053a891a851a850a8918484a174a1a381a081))).map Grid.toRows)
private def box17503_15_gram1729_run0 : Option (Grid 11) := box17503_15_gram1729_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1729_run0_eq : (box17503_15_gram1725_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0954375a154a1a98193814381a251215053a891a851a850a8918484a174a1a381a081)) = box17503_15_gram1729_run0 := by decide +kernel

private def box17503_15_gram1729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1729_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0954375a154a1a98193814381a251215053a8))).map Grid.toRows)
private def box17503_15_gram1729_run8 : Option (Grid 11) := box17503_15_gram1729_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1729_run8_eq : (box17503_15_gram1729_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0954375a154a1a98193814381a251215053a8)) = box17503_15_gram1729_run8 := by decide +kernel

private def box17503_15_gram1729_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1729_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a09543))).map Grid.toRows)
private def box17503_15_gram1729_run16 : Option (Grid 11) := box17503_15_gram1729_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1729_run16_eq : (box17503_15_gram1729_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a09543)) = box17503_15_gram1729_run16 := by decide +kernel

private theorem box17503_15_gram1729_run : box17503_15_gram1725_right.bind (run row17503Orientation.signs 23 0xa28582a0a28582a0a28582a0954375a154a1a98193814381a251215053a891a851a850a8918484a174a1a381a081) = box17503_15_gram1729_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa28582a0a28582a0a28582a0954375a154a1a98193814381a251215053a891a851a850a8918484a174a1a381a081 box17503_15_gram1729_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0954375a154a1a98193814381a251215053a8 box17503_15_gram1729_run8_eq (box17503_15_gram1729_run16_eq))

private def box17503_15_gram1729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1729_run16 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram1729_left : Option (Grid 11) := box17503_15_gram1729_leftRows.map Grid.ofRows
private theorem box17503_15_gram1729_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1729_run16 0 0 8 10 (-59891209889708) false = box17503_15_gram1729_left := by decide +kernel

private def box17503_15_gram1729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1729_run16 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram1729_right : Option (Grid 11) := box17503_15_gram1729_rightRows.map Grid.ofRows
private theorem box17503_15_gram1729_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1729_run16 0 0 8 10 (-59891209889708) true = box17503_15_gram1729_right := by decide +kernel

private def box17503_15_gram1730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1729_left.bind (run row17503Orientation.signs 8 0x8094905292a121a095a891a850a89276a28597a140a1a981a081725182a021a0))).map Grid.toRows)
private def box17503_15_gram1730_run0 : Option (Grid 11) := box17503_15_gram1730_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1730_run0_eq : (box17503_15_gram1729_left.bind (run row17503Orientation.signs 8 0x8094905292a121a095a891a850a89276a28597a140a1a981a081725182a021a0)) = box17503_15_gram1730_run0 := by decide +kernel

private def box17503_15_gram1730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1730_run0.bind (run row17503Orientation.signs 8 0x8094905292a121a095a891a850a89276))).map Grid.toRows)
private def box17503_15_gram1730_run8 : Option (Grid 11) := box17503_15_gram1730_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1730_run8_eq : (box17503_15_gram1730_run0.bind (run row17503Orientation.signs 8 0x8094905292a121a095a891a850a89276)) = box17503_15_gram1730_run8 := by decide +kernel

private theorem box17503_15_gram1730_run : box17503_15_gram1729_left.bind (run row17503Orientation.signs 16 0x8094905292a121a095a891a850a89276a28597a140a1a981a081725182a021a0) = box17503_15_gram1730_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8094905292a121a095a891a850a89276a28597a140a1a981a081725182a021a0 box17503_15_gram1730_run0_eq (box17503_15_gram1730_run8_eq)

def box17503_15_gram1730 : Tree 11 := .close 16 0x8094905292a121a095a891a850a89276a28597a140a1a981a081725182a021a0
private theorem box17503_15_gram1730_checked : box17503_15_gram1730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1729_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1730_run (by decide +kernel)

private def box17503_15_gram1731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1729_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9817251425182a021a095a893a853a851a8a285918487a184a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1731_run0 : Option (Grid 11) := box17503_15_gram1731_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1731_run0_eq : (box17503_15_gram1729_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9817251425182a021a095a893a853a851a8a285918487a184a1a381a08182a0)) = box17503_15_gram1731_run0 := by decide +kernel

private def box17503_15_gram1731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1731_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9817251425182a021a095a893a853a8))).map Grid.toRows)
private def box17503_15_gram1731_run8 : Option (Grid 11) := box17503_15_gram1731_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1731_run8_eq : (box17503_15_gram1731_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9817251425182a021a095a893a853a8)) = box17503_15_gram1731_run8 := by decide +kernel

private def box17503_15_gram1731_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1731_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1))).map Grid.toRows)
private def box17503_15_gram1731_run16 : Option (Grid 11) := box17503_15_gram1731_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1731_run16_eq : (box17503_15_gram1731_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1)) = box17503_15_gram1731_run16 := by decide +kernel

private def box17503_15_gram1731_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1731_run16.bind (run row17503Orientation.signs 2 0x429882a7))).map Grid.toRows)
private def box17503_15_gram1731_run24 : Option (Grid 11) := box17503_15_gram1731_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1731_run24_eq : (box17503_15_gram1731_run16.bind (run row17503Orientation.signs 2 0x429882a7)) = box17503_15_gram1731_run24 := by decide +kernel

private theorem box17503_15_gram1731_run : box17503_15_gram1729_right.bind (run row17503Orientation.signs 26 0x429882a742a772969276a2859285954397a154a1a9817251425182a021a095a893a853a851a8a285918487a184a1a381a08182a0) = box17503_15_gram1731_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x429882a742a772969276a2859285954397a154a1a9817251425182a021a095a893a853a851a8a285918487a184a1a381a08182a0 box17503_15_gram1731_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x429882a742a772969276a2859285954397a154a1a9817251425182a021a095a893a853a8 box17503_15_gram1731_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x429882a742a772969276a2859285954397a154a1 box17503_15_gram1731_run16_eq (box17503_15_gram1731_run24_eq)))

def box17503_15_gram1731 : Tree 11 := .close 26 0x429882a742a772969276a2859285954397a154a1a9817251425182a021a095a893a853a851a8a285918487a184a1a381a08182a0
private theorem box17503_15_gram1731_checked : box17503_15_gram1731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1729_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1731_run (by decide +kernel)

def box17503_15_gram1729 : Tree 11 := .split 23 0xa28582a0a28582a0a28582a0954375a154a1a98193814381a251215053a891a851a850a8918484a174a1a381a081 8 10 (-59891209889708) box17503_15_gram1730 box17503_15_gram1731
private theorem box17503_15_gram1729_checked : box17503_15_gram1729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1725_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1729_run box17503_15_gram1729_left_eq box17503_15_gram1729_right_eq box17503_15_gram1730_checked box17503_15_gram1731_checked

def box17503_15_gram1725 : Tree 11 := .split 4 0x90a440a1a0818031 1 10 (109005771662428) box17503_15_gram1726 box17503_15_gram1729
private theorem box17503_15_gram1725_checked : box17503_15_gram1725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1724_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1725_run box17503_15_gram1725_left_eq box17503_15_gram1725_right_eq box17503_15_gram1726_checked box17503_15_gram1729_checked

private def box17503_15_gram1732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1724_right.bind (run row17503Orientation.signs 7 0x903191a89384918484a143818031))).map Grid.toRows)
private def box17503_15_gram1732_run0 : Option (Grid 11) := box17503_15_gram1732_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1732_run0_eq : (box17503_15_gram1724_right.bind (run row17503Orientation.signs 7 0x903191a89384918484a143818031)) = box17503_15_gram1732_run0 := by decide +kernel

private theorem box17503_15_gram1732_run : box17503_15_gram1724_right.bind (run row17503Orientation.signs 7 0x903191a89384918484a143818031) = box17503_15_gram1732_run0 :=
  box17503_15_gram1732_run0_eq

private def box17503_15_gram1732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1732_run0 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1732_left : Option (Grid 11) := box17503_15_gram1732_leftRows.map Grid.ofRows
private theorem box17503_15_gram1732_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1732_run0 0 0 1 10 (109005771662428) false = box17503_15_gram1732_left := by decide +kernel

private def box17503_15_gram1732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1732_run0 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1732_right : Option (Grid 11) := box17503_15_gram1732_rightRows.map Grid.ofRows
private theorem box17503_15_gram1732_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1732_run0 0 0 1 10 (109005771662428) true = box17503_15_gram1732_right := by decide +kernel

private def box17503_15_gram1733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1732_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a14381a251a941215051a850a8938484a1a081))).map Grid.toRows)
private def box17503_15_gram1733_run0 : Option (Grid 11) := box17503_15_gram1733_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1733_run0_eq : (box17503_15_gram1732_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a14381a251a941215051a850a8938484a1a081)) = box17503_15_gram1733_run0 := by decide +kernel

private def box17503_15_gram1733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1733_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a14381))).map Grid.toRows)
private def box17503_15_gram1733_run8 : Option (Grid 11) := box17503_15_gram1733_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1733_run8_eq : (box17503_15_gram1733_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a14381)) = box17503_15_gram1733_run8 := by decide +kernel

private def box17503_15_gram1733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1733_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_15_gram1733_run16 : Option (Grid 11) := box17503_15_gram1733_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1733_run16_eq : (box17503_15_gram1733_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0)) = box17503_15_gram1733_run16 := by decide +kernel

private def box17503_15_gram1733_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1733_run16.bind (run row17503Orientation.signs 6 0xa25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_15_gram1733_run24 : Option (Grid 11) := box17503_15_gram1733_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1733_run24_eq : (box17503_15_gram1733_run16.bind (run row17503Orientation.signs 6 0xa25121a0a25121a0a25121a0)) = box17503_15_gram1733_run24 := by decide +kernel

private theorem box17503_15_gram1733_run : box17503_15_gram1732_left.bind (run row17503Orientation.signs 30 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a14381a251a941215051a850a8938484a1a081) = box17503_15_gram1733_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a14381a251a941215051a850a8938484a1a081 box17503_15_gram1733_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a14381 box17503_15_gram1733_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0 box17503_15_gram1733_run16_eq (box17503_15_gram1733_run24_eq)))

private def box17503_15_gram1733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1733_run24 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram1733_left : Option (Grid 11) := box17503_15_gram1733_leftRows.map Grid.ofRows
private theorem box17503_15_gram1733_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1733_run24 0 0 8 10 (-59891209889708) false = box17503_15_gram1733_left := by decide +kernel

private def box17503_15_gram1733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1733_run24 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram1733_right : Option (Grid 11) := box17503_15_gram1733_rightRows.map Grid.ofRows
private theorem box17503_15_gram1733_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1733_run24 0 0 8 10 (-59891209889708) true = box17503_15_gram1733_right := by decide +kernel

private def box17503_15_gram1734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1733_left.bind (run row17503Orientation.signs 8 0x1043439292a142a1a271a25121a0321021a993a87296927697a192a1a25172514251a94121a091a851a8a285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1734_run0 : Option (Grid 11) := box17503_15_gram1734_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1734_run0_eq : (box17503_15_gram1733_left.bind (run row17503Orientation.signs 8 0x1043439292a142a1a271a25121a0321021a993a87296927697a192a1a25172514251a94121a091a851a8a285918484a140a1a381a08182a0)) = box17503_15_gram1734_run0 := by decide +kernel

private def box17503_15_gram1734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1734_run0.bind (run row17503Orientation.signs 8 0x1043439292a142a1a271a25121a0321021a993a87296927697a192a1a25172514251a94121a091a8))).map Grid.toRows)
private def box17503_15_gram1734_run8 : Option (Grid 11) := box17503_15_gram1734_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1734_run8_eq : (box17503_15_gram1734_run0.bind (run row17503Orientation.signs 8 0x1043439292a142a1a271a25121a0321021a993a87296927697a192a1a25172514251a94121a091a8)) = box17503_15_gram1734_run8 := by decide +kernel

private def box17503_15_gram1734_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1734_run8.bind (run row17503Orientation.signs 8 0x1043439292a142a1a271a25121a0321021a993a872969276))).map Grid.toRows)
private def box17503_15_gram1734_run16 : Option (Grid 11) := box17503_15_gram1734_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1734_run16_eq : (box17503_15_gram1734_run8.bind (run row17503Orientation.signs 8 0x1043439292a142a1a271a25121a0321021a993a872969276)) = box17503_15_gram1734_run16 := by decide +kernel

private def box17503_15_gram1734_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1734_run16.bind (run row17503Orientation.signs 4 0x1043439292a142a1))).map Grid.toRows)
private def box17503_15_gram1734_run24 : Option (Grid 11) := box17503_15_gram1734_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1734_run24_eq : (box17503_15_gram1734_run16.bind (run row17503Orientation.signs 4 0x1043439292a142a1)) = box17503_15_gram1734_run24 := by decide +kernel

private theorem box17503_15_gram1734_run : box17503_15_gram1733_left.bind (run row17503Orientation.signs 28 0x1043439292a142a1a271a25121a0321021a993a87296927697a192a1a25172514251a94121a091a851a8a285918484a140a1a381a08182a0) = box17503_15_gram1734_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x1043439292a142a1a271a25121a0321021a993a87296927697a192a1a25172514251a94121a091a851a8a285918484a140a1a381a08182a0 box17503_15_gram1734_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x1043439292a142a1a271a25121a0321021a993a87296927697a192a1a25172514251a94121a091a8 box17503_15_gram1734_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x1043439292a142a1a271a25121a0321021a993a872969276 box17503_15_gram1734_run16_eq (box17503_15_gram1734_run24_eq)))

def box17503_15_gram1734 : Tree 11 := .close 28 0x1043439292a142a1a271a25121a0321021a993a87296927697a192a1a25172514251a94121a091a851a8a285918484a140a1a381a08182a0
private theorem box17503_15_gram1734_checked : box17503_15_gram1734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1733_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1734_run (by decide +kernel)

private def box17503_15_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1733_right.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276a2859285954397a175a154a17251a94182a021a095a893a853a891a851a850a8a2859184908484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1735_run0 : Option (Grid 11) := box17503_15_gram1735_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1735_run0_eq : (box17503_15_gram1733_right.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276a2859285954397a175a154a17251a94182a021a095a893a853a891a851a850a8a2859184908484a140a1a381a08182a0)) = box17503_15_gram1735_run0 := by decide +kernel

private def box17503_15_gram1735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1735_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276a2859285954397a175a154a17251a94182a021a095a893a853a891a851a850a8))).map Grid.toRows)
private def box17503_15_gram1735_run8 : Option (Grid 11) := box17503_15_gram1735_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1735_run8_eq : (box17503_15_gram1735_run0.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276a2859285954397a175a154a17251a94182a021a095a893a853a891a851a850a8)) = box17503_15_gram1735_run8 := by decide +kernel

private def box17503_15_gram1735_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1735_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276a2859285954397a175a154a17251a941))).map Grid.toRows)
private def box17503_15_gram1735_run16 : Option (Grid 11) := box17503_15_gram1735_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1735_run16_eq : (box17503_15_gram1735_run8.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276a2859285954397a175a154a17251a941)) = box17503_15_gram1735_run16 := by decide +kernel

private def box17503_15_gram1735_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1735_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276))).map Grid.toRows)
private def box17503_15_gram1735_run24 : Option (Grid 11) := box17503_15_gram1735_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1735_run24_eq : (box17503_15_gram1735_run16.bind (run row17503Orientation.signs 8 0x907370929762905292a1a271a251725121a093a872969276)) = box17503_15_gram1735_run24 := by decide +kernel

private def box17503_15_gram1735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1735_run24.bind (run row17503Orientation.signs 4 0x9073709297629052))).map Grid.toRows)
private def box17503_15_gram1735_run32 : Option (Grid 11) := box17503_15_gram1735_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1735_run32_eq : (box17503_15_gram1735_run24.bind (run row17503Orientation.signs 4 0x9073709297629052)) = box17503_15_gram1735_run32 := by decide +kernel

private theorem box17503_15_gram1735_run : box17503_15_gram1733_right.bind (run row17503Orientation.signs 36 0x907370929762905292a1a271a251725121a093a872969276a2859285954397a175a154a17251a94182a021a095a893a853a891a851a850a8a2859184908484a140a1a381a08182a0) = box17503_15_gram1735_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x907370929762905292a1a271a251725121a093a872969276a2859285954397a175a154a17251a94182a021a095a893a853a891a851a850a8a2859184908484a140a1a381a08182a0 box17503_15_gram1735_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x907370929762905292a1a271a251725121a093a872969276a2859285954397a175a154a17251a94182a021a095a893a853a891a851a850a8 box17503_15_gram1735_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x907370929762905292a1a271a251725121a093a872969276a2859285954397a175a154a17251a941 box17503_15_gram1735_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x907370929762905292a1a271a251725121a093a872969276 box17503_15_gram1735_run24_eq (box17503_15_gram1735_run32_eq))))

def box17503_15_gram1735 : Tree 11 := .close 36 0x907370929762905292a1a271a251725121a093a872969276a2859285954397a175a154a17251a94182a021a095a893a853a891a851a850a8a2859184908484a140a1a381a08182a0
private theorem box17503_15_gram1735_checked : box17503_15_gram1735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1733_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1735_run (by decide +kernel)

def box17503_15_gram1733 : Tree 11 := .split 30 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a075a14381a251a941215051a850a8938484a1a081 8 10 (-59891209889708) box17503_15_gram1734 box17503_15_gram1735
private theorem box17503_15_gram1733_checked : box17503_15_gram1733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1732_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1733_run box17503_15_gram1733_left_eq box17503_15_gram1733_right_eq box17503_15_gram1734_checked box17503_15_gram1735_checked

private def box17503_15_gram1736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1732_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251a941215091a851a850a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram1736_run0 : Option (Grid 11) := box17503_15_gram1736_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1736_run0_eq : (box17503_15_gram1732_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251a941215091a851a850a8918484a1a081)) = box17503_15_gram1736_run0 := by decide +kernel

private def box17503_15_gram1736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1736_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_15_gram1736_run8 : Option (Grid 11) := box17503_15_gram1736_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1736_run8_eq : (box17503_15_gram1736_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251)) = box17503_15_gram1736_run8 := by decide +kernel

private def box17503_15_gram1736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1736_run8.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_15_gram1736_run16 : Option (Grid 11) := box17503_15_gram1736_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1736_run16_eq : (box17503_15_gram1736_run8.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a0a251)) = box17503_15_gram1736_run16 := by decide +kernel

private theorem box17503_15_gram1736_run : box17503_15_gram1732_right.bind (run row17503Orientation.signs 23 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251a941215091a851a850a8918484a1a081) = box17503_15_gram1736_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251a941215091a851a850a8918484a1a081 box17503_15_gram1736_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251 box17503_15_gram1736_run8_eq (box17503_15_gram1736_run16_eq))

private def box17503_15_gram1736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1736_run16 0 0 8 10 (-59891209889708) false).map Grid.toRows)
private def box17503_15_gram1736_left : Option (Grid 11) := box17503_15_gram1736_leftRows.map Grid.ofRows
private theorem box17503_15_gram1736_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1736_run16 0 0 8 10 (-59891209889708) false = box17503_15_gram1736_left := by decide +kernel

private def box17503_15_gram1736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1736_run16 0 0 8 10 (-59891209889708) true).map Grid.toRows)
private def box17503_15_gram1736_right : Option (Grid 11) := box17503_15_gram1736_rightRows.map Grid.ofRows
private theorem box17503_15_gram1736_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1736_run16 0 0 8 10 (-59891209889708) true = box17503_15_gram1736_right := by decide +kernel

private def box17503_15_gram1737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1736_left.bind (run row17503Orientation.signs 8 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543a251725121a097a895a893a897a175a14381a251a941503121a053a891a851a850a89184908487a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1737_run0 : Option (Grid 11) := box17503_15_gram1737_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1737_run0_eq : (box17503_15_gram1736_left.bind (run row17503Orientation.signs 8 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543a251725121a097a895a893a897a175a14381a251a941503121a053a891a851a850a89184908487a184a140a1a381a081)) = box17503_15_gram1737_run0 := by decide +kernel

private def box17503_15_gram1737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1737_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543a251725121a097a895a893a897a175a14381a251a941503121a053a891a851a8))).map Grid.toRows)
private def box17503_15_gram1737_run8 : Option (Grid 11) := box17503_15_gram1737_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1737_run8_eq : (box17503_15_gram1737_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543a251725121a097a895a893a897a175a14381a251a941503121a053a891a851a8)) = box17503_15_gram1737_run8 := by decide +kernel

private def box17503_15_gram1737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1737_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543a251725121a097a895a893a897a175a1))).map Grid.toRows)
private def box17503_15_gram1737_run16 : Option (Grid 11) := box17503_15_gram1737_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1737_run16_eq : (box17503_15_gram1737_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543a251725121a097a895a893a897a175a1)) = box17503_15_gram1737_run16 := by decide +kernel

private def box17503_15_gram1737_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1737_run16.bind (run row17503Orientation.signs 8 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543))).map Grid.toRows)
private def box17503_15_gram1737_run24 : Option (Grid 11) := box17503_15_gram1737_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1737_run24_eq : (box17503_15_gram1737_run16.bind (run row17503Orientation.signs 8 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543)) = box17503_15_gram1737_run24 := by decide +kernel

private def box17503_15_gram1737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1737_run24.bind (run row17503Orientation.signs 8 0x905292a150a1a271a941a0419041a980914091304098729692769052))).map Grid.toRows)
private def box17503_15_gram1737_run32 : Option (Grid 11) := box17503_15_gram1737_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1737_run32_eq : (box17503_15_gram1737_run24.bind (run row17503Orientation.signs 8 0x905292a150a1a271a941a0419041a980914091304098729692769052)) = box17503_15_gram1737_run32 := by decide +kernel

private def box17503_15_gram1737_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1737_run32.bind (run row17503Orientation.signs 6 0x905292a150a1a271a941a041))).map Grid.toRows)
private def box17503_15_gram1737_run40 : Option (Grid 11) := box17503_15_gram1737_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1737_run40_eq : (box17503_15_gram1737_run32.bind (run row17503Orientation.signs 6 0x905292a150a1a271a941a041)) = box17503_15_gram1737_run40 := by decide +kernel

private theorem box17503_15_gram1737_run : box17503_15_gram1736_left.bind (run row17503Orientation.signs 46 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543a251725121a097a895a893a897a175a14381a251a941503121a053a891a851a850a89184908487a184a140a1a381a081) = box17503_15_gram1737_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543a251725121a097a895a893a897a175a14381a251a941503121a053a891a851a850a89184908487a184a140a1a381a081 box17503_15_gram1737_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543a251725121a097a895a893a897a175a14381a251a941503121a053a891a851a8 box17503_15_gram1737_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543a251725121a097a895a893a897a175a1 box17503_15_gram1737_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543 box17503_15_gram1737_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a150a1a271a941a0419041a980914091304098729692769052 box17503_15_gram1737_run32_eq (box17503_15_gram1737_run40_eq)))))

def box17503_15_gram1737 : Tree 11 := .close 46 0x905292a150a1a271a941a0419041a98091409130409872969276905292a1a251725121a097a89276a9439543a251725121a097a895a893a897a175a14381a251a941503121a053a891a851a850a89184908487a184a140a1a381a081
private theorem box17503_15_gram1737_checked : box17503_15_gram1737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1736_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1737_run (by decide +kernel)

private def box17503_15_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1736_right.bind (run row17503Orientation.signs 8 0x809440939052927692859543725182a021a097a893a8a94397a175a154a14381a25121a095a893a853a851a850a8918487a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1738_run0 : Option (Grid 11) := box17503_15_gram1738_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1738_run0_eq : (box17503_15_gram1736_right.bind (run row17503Orientation.signs 8 0x809440939052927692859543725182a021a097a893a8a94397a175a154a14381a25121a095a893a853a851a850a8918487a184a140a1a381a081a25121a0)) = box17503_15_gram1738_run0 := by decide +kernel

private def box17503_15_gram1738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1738_run0.bind (run row17503Orientation.signs 8 0x809440939052927692859543725182a021a097a893a8a94397a175a154a14381a25121a095a893a853a851a850a8))).map Grid.toRows)
private def box17503_15_gram1738_run8 : Option (Grid 11) := box17503_15_gram1738_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1738_run8_eq : (box17503_15_gram1738_run0.bind (run row17503Orientation.signs 8 0x809440939052927692859543725182a021a097a893a8a94397a175a154a14381a25121a095a893a853a851a850a8)) = box17503_15_gram1738_run8 := by decide +kernel

private def box17503_15_gram1738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1738_run8.bind (run row17503Orientation.signs 8 0x809440939052927692859543725182a021a097a893a8a94397a175a154a1))).map Grid.toRows)
private def box17503_15_gram1738_run16 : Option (Grid 11) := box17503_15_gram1738_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1738_run16_eq : (box17503_15_gram1738_run8.bind (run row17503Orientation.signs 8 0x809440939052927692859543725182a021a097a893a8a94397a175a154a1)) = box17503_15_gram1738_run16 := by decide +kernel

private def box17503_15_gram1738_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1738_run16.bind (run row17503Orientation.signs 7 0x8094409390529276928595437251))).map Grid.toRows)
private def box17503_15_gram1738_run24 : Option (Grid 11) := box17503_15_gram1738_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1738_run24_eq : (box17503_15_gram1738_run16.bind (run row17503Orientation.signs 7 0x8094409390529276928595437251)) = box17503_15_gram1738_run24 := by decide +kernel

private theorem box17503_15_gram1738_run : box17503_15_gram1736_right.bind (run row17503Orientation.signs 31 0x809440939052927692859543725182a021a097a893a8a94397a175a154a14381a25121a095a893a853a851a850a8918487a184a140a1a381a081a25121a0) = box17503_15_gram1738_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x809440939052927692859543725182a021a097a893a8a94397a175a154a14381a25121a095a893a853a851a850a8918487a184a140a1a381a081a25121a0 box17503_15_gram1738_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x809440939052927692859543725182a021a097a893a8a94397a175a154a14381a25121a095a893a853a851a850a8 box17503_15_gram1738_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x809440939052927692859543725182a021a097a893a8a94397a175a154a1 box17503_15_gram1738_run16_eq (box17503_15_gram1738_run24_eq)))

def box17503_15_gram1738 : Tree 11 := .close 31 0x809440939052927692859543725182a021a097a893a8a94397a175a154a14381a25121a095a893a853a851a850a8918487a184a140a1a381a081a25121a0
private theorem box17503_15_gram1738_checked : box17503_15_gram1738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1736_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1738_run (by decide +kernel)

def box17503_15_gram1736 : Tree 11 := .split 23 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a251a941215091a851a850a8918484a1a081 8 10 (-59891209889708) box17503_15_gram1737 box17503_15_gram1738
private theorem box17503_15_gram1736_checked : box17503_15_gram1736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1732_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1736_run box17503_15_gram1736_left_eq box17503_15_gram1736_right_eq box17503_15_gram1737_checked box17503_15_gram1738_checked

def box17503_15_gram1732 : Tree 11 := .split 7 0x903191a89384918484a143818031 1 10 (109005771662428) box17503_15_gram1733 box17503_15_gram1736
private theorem box17503_15_gram1732_checked : box17503_15_gram1732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1724_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1732_run box17503_15_gram1732_left_eq box17503_15_gram1732_right_eq box17503_15_gram1733_checked box17503_15_gram1736_checked

def box17503_15_gram1724 : Tree 11 := .split 5 0x745187a575a154a151a8 1 8 (189161105121101) box17503_15_gram1725 box17503_15_gram1732
private theorem box17503_15_gram1724_checked : box17503_15_gram1724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1706_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1724_run box17503_15_gram1724_left_eq box17503_15_gram1724_right_eq box17503_15_gram1725_checked box17503_15_gram1732_checked

def box17503_15_gram1706 : Tree 11 := .split 0 0x0 8 10 (-66030530111298) box17503_15_gram1707 box17503_15_gram1724
theorem box17503_15_gram1706_checked : box17503_15_gram1706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1705_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1706_run box17503_15_gram1706_left_eq box17503_15_gram1706_right_eq box17503_15_gram1707_checked box17503_15_gram1724_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

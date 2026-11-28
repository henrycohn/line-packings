module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram1707_run : box27686_28_gram1691_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1691_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1691_right

private def box27686_28_gram1707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1691_right 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1707_left : Option (Grid 12) := box27686_28_gram1707_leftRows.map Grid.ofRows
private theorem box27686_28_gram1707_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1691_right 0 0 1 7 (-39887057426491) false = box27686_28_gram1707_left := by decide +kernel

private def box27686_28_gram1707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1691_right 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1707_right : Option (Grid 12) := box27686_28_gram1707_rightRows.map Grid.ofRows
private theorem box27686_28_gram1707_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1691_right 0 0 1 7 (-39887057426491) true = box27686_28_gram1707_right := by decide +kernel

private def box27686_28_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1707_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717651))).map Grid.toRows)
private def box27686_28_gram1708_run0 : Option (Grid 12) := box27686_28_gram1708_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1708_run0_eq : (box27686_28_gram1707_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717651)) = box27686_28_gram1708_run0 := by decide +kernel

private theorem box27686_28_gram1708_run : box27686_28_gram1707_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717651) = box27686_28_gram1708_run0 :=
  box27686_28_gram1708_run0_eq

private def box27686_28_gram1708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1708_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram1708_left : Option (Grid 12) := box27686_28_gram1708_leftRows.map Grid.ofRows
private theorem box27686_28_gram1708_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1708_run0 0 0 3 7 (85645644171039) false = box27686_28_gram1708_left := by decide +kernel

private def box27686_28_gram1708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1708_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram1708_right : Option (Grid 12) := box27686_28_gram1708_rightRows.map Grid.ofRows
private theorem box27686_28_gram1708_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1708_run0 0 0 3 7 (85645644171039) true = box27686_28_gram1708_right := by decide +kernel

private def box27686_28_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1708_left.bind (run row27686Orientation.signs 16 0x984084a021738073914363724031327087a38493a073a072a371537143717031))).map Grid.toRows)
private def box27686_28_gram1709_run0 : Option (Grid 12) := box27686_28_gram1709_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1709_run0_eq : (box27686_28_gram1708_left.bind (run row27686Orientation.signs 16 0x984084a021738073914363724031327087a38493a073a072a371537143717031)) = box27686_28_gram1709_run0 := by decide +kernel

private theorem box27686_28_gram1709_run : box27686_28_gram1708_left.bind (run row27686Orientation.signs 16 0x984084a021738073914363724031327087a38493a073a072a371537143717031) = box27686_28_gram1709_run0 :=
  box27686_28_gram1709_run0_eq

private def box27686_28_gram1709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1709_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1709_left : Option (Grid 12) := box27686_28_gram1709_leftRows.map Grid.ofRows
private theorem box27686_28_gram1709_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1709_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1709_left := by decide +kernel

private def box27686_28_gram1709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1709_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1709_right : Option (Grid 12) := box27686_28_gram1709_rightRows.map Grid.ofRows
private theorem box27686_28_gram1709_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1709_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1709_right := by decide +kernel

private def box27686_28_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1709_left.bind (run row27686Orientation.signs 30 0x86b996b898b696758671762196b88675617598a38573975387a186217621a94061a581939783a65376536352537195418273527375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1710_run0 : Option (Grid 12) := box27686_28_gram1710_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1710_run0_eq : (box27686_28_gram1709_left.bind (run row27686Orientation.signs 30 0x86b996b898b696758671762196b88675617598a38573975387a186217621a94061a581939783a65376536352537195418273527375a154a1a471a371)) = box27686_28_gram1710_run0 := by decide +kernel

private theorem box27686_28_gram1710_run : box27686_28_gram1709_left.bind (run row27686Orientation.signs 30 0x86b996b898b696758671762196b88675617598a38573975387a186217621a94061a581939783a65376536352537195418273527375a154a1a471a371) = box27686_28_gram1710_run0 :=
  box27686_28_gram1710_run0_eq

def box27686_28_gram1710 : Tree 12 := .close 30 0x86b996b898b696758671762196b88675617598a38573975387a186217621a94061a581939783a65376536352537195418273527375a154a1a471a371
private theorem box27686_28_gram1710_checked : box27686_28_gram1710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1709_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1710_run (by decide +kernel)

private def box27686_28_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1709_right.bind (run row27686Orientation.signs 32 0x96b898b696758671762186b996b89675617598a39671957186217621a94061a58193978382739753a6537653914363525371954143a787a35273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1711_run0 : Option (Grid 12) := box27686_28_gram1711_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1711_run0_eq : (box27686_28_gram1709_right.bind (run row27686Orientation.signs 32 0x96b898b696758671762186b996b89675617598a39671957186217621a94061a58193978382739753a6537653914363525371954143a787a35273a07375a154a1a471a371)) = box27686_28_gram1711_run0 := by decide +kernel

private def box27686_28_gram1711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1711_run0.bind (run row27686Orientation.signs 2 0x96b898b6))).map Grid.toRows)
private def box27686_28_gram1711_run32 : Option (Grid 12) := box27686_28_gram1711_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1711_run32_eq : (box27686_28_gram1711_run0.bind (run row27686Orientation.signs 2 0x96b898b6)) = box27686_28_gram1711_run32 := by decide +kernel

private theorem box27686_28_gram1711_run : box27686_28_gram1709_right.bind (run row27686Orientation.signs 34 0x96b898b696758671762186b996b89675617598a39671957186217621a94061a58193978382739753a6537653914363525371954143a787a35273a07375a154a1a471a371) = box27686_28_gram1711_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x96b898b696758671762186b996b89675617598a39671957186217621a94061a58193978382739753a6537653914363525371954143a787a35273a07375a154a1a471a371 box27686_28_gram1711_run0_eq (box27686_28_gram1711_run32_eq)

def box27686_28_gram1711 : Tree 12 := .close 34 0x96b898b696758671762186b996b89675617598a39671957186217621a94061a58193978382739753a6537653914363525371954143a787a35273a07375a154a1a471a371
private theorem box27686_28_gram1711_checked : box27686_28_gram1711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1709_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1711_run (by decide +kernel)

def box27686_28_gram1709 : Tree 12 := .split 16 0x984084a021738073914363724031327087a38493a073a072a371537143717031 1 10 (113325084851051) box27686_28_gram1710 box27686_28_gram1711
private theorem box27686_28_gram1709_checked : box27686_28_gram1709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1708_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1709_run box27686_28_gram1709_left_eq box27686_28_gram1709_right_eq box27686_28_gram1710_checked box27686_28_gram1711_checked

private def box27686_28_gram1712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1708_right.bind (run row27686Orientation.signs 17 0x637276536372984084a0217380734031327087a38493a073a072a371537143717031))).map Grid.toRows)
private def box27686_28_gram1712_run0 : Option (Grid 12) := box27686_28_gram1712_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1712_run0_eq : (box27686_28_gram1708_right.bind (run row27686Orientation.signs 17 0x637276536372984084a0217380734031327087a38493a073a072a371537143717031)) = box27686_28_gram1712_run0 := by decide +kernel

private theorem box27686_28_gram1712_run : box27686_28_gram1708_right.bind (run row27686Orientation.signs 17 0x637276536372984084a0217380734031327087a38493a073a072a371537143717031) = box27686_28_gram1712_run0 :=
  box27686_28_gram1712_run0_eq

private def box27686_28_gram1712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1712_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1712_left : Option (Grid 12) := box27686_28_gram1712_leftRows.map Grid.ofRows
private theorem box27686_28_gram1712_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1712_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1712_left := by decide +kernel

private def box27686_28_gram1712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1712_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1712_right : Option (Grid 12) := box27686_28_gram1712_rightRows.map Grid.ofRows
private theorem box27686_28_gram1712_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1712_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1712_right := by decide +kernel

private def box27686_28_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1712_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758671762196b88675617598a3857397539571954186217621a94061a5819397838273a653765391436352537187a3527375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1713_run0 : Option (Grid 12) := box27686_28_gram1713_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1713_run0_eq : (box27686_28_gram1712_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758671762196b88675617598a3857397539571954186217621a94061a5819397838273a653765391436352537187a3527375a154a1a471a371)) = box27686_28_gram1713_run0 := by decide +kernel

private def box27686_28_gram1713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1713_run0.bind (run row27686Orientation.signs 2 0x826186b9))).map Grid.toRows)
private def box27686_28_gram1713_run32 : Option (Grid 12) := box27686_28_gram1713_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1713_run32_eq : (box27686_28_gram1713_run0.bind (run row27686Orientation.signs 2 0x826186b9)) = box27686_28_gram1713_run32 := by decide +kernel

private theorem box27686_28_gram1713_run : box27686_28_gram1712_left.bind (run row27686Orientation.signs 34 0x826186b996b898b6967561758671762196b88675617598a3857397539571954186217621a94061a5819397838273a653765391436352537187a3527375a154a1a471a371) = box27686_28_gram1713_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x826186b996b898b6967561758671762196b88675617598a3857397539571954186217621a94061a5819397838273a653765391436352537187a3527375a154a1a471a371 box27686_28_gram1713_run0_eq (box27686_28_gram1713_run32_eq)

def box27686_28_gram1713 : Tree 12 := .close 34 0x826186b996b898b6967561758671762196b88675617598a3857397539571954186217621a94061a5819397838273a653765391436352537187a3527375a154a1a471a371
private theorem box27686_28_gram1713_checked : box27686_28_gram1713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1712_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1713_run (by decide +kernel)

private def box27686_28_gram1714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1712_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758621762186b996b896758675617598a3857397539571954186217621a94061a5819397838273a653765391436352537143a787a35273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram1714_run0 : Option (Grid 12) := box27686_28_gram1714_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1714_run0_eq : (box27686_28_gram1712_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758621762186b996b896758675617598a3857397539571954186217621a94061a5819397838273a653765391436352537143a787a35273a07375a154a182a1a471a371)) = box27686_28_gram1714_run0 := by decide +kernel

private def box27686_28_gram1714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1714_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758621))).map Grid.toRows)
private def box27686_28_gram1714_run32 : Option (Grid 12) := box27686_28_gram1714_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1714_run32_eq : (box27686_28_gram1714_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758621)) = box27686_28_gram1714_run32 := by decide +kernel

private theorem box27686_28_gram1714_run : box27686_28_gram1712_right.bind (run row27686Orientation.signs 37 0x86b996b898b696758621762186b996b896758675617598a3857397539571954186217621a94061a5819397838273a653765391436352537143a787a35273a07375a154a182a1a471a371) = box27686_28_gram1714_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696758621762186b996b896758675617598a3857397539571954186217621a94061a5819397838273a653765391436352537143a787a35273a07375a154a182a1a471a371 box27686_28_gram1714_run0_eq (box27686_28_gram1714_run32_eq)

def box27686_28_gram1714 : Tree 12 := .close 37 0x86b996b898b696758621762186b996b896758675617598a3857397539571954186217621a94061a5819397838273a653765391436352537143a787a35273a07375a154a182a1a471a371
private theorem box27686_28_gram1714_checked : box27686_28_gram1714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1712_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1714_run (by decide +kernel)

def box27686_28_gram1712 : Tree 12 := .split 17 0x637276536372984084a0217380734031327087a38493a073a072a371537143717031 1 10 (113325084851051) box27686_28_gram1713 box27686_28_gram1714
private theorem box27686_28_gram1712_checked : box27686_28_gram1712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1708_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1712_run box27686_28_gram1712_left_eq box27686_28_gram1712_right_eq box27686_28_gram1713_checked box27686_28_gram1714_checked

def box27686_28_gram1708 : Tree 12 := .split 5 0x43a775a1a471a3717651 3 7 (85645644171039) box27686_28_gram1709 box27686_28_gram1712
private theorem box27686_28_gram1708_checked : box27686_28_gram1708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1707_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1708_run box27686_28_gram1708_left_eq box27686_28_gram1708_right_eq box27686_28_gram1709_checked box27686_28_gram1712_checked

private def box27686_28_gram1715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1707_right.bind (run row27686Orientation.signs 3 0x75a1a4717031))).map Grid.toRows)
private def box27686_28_gram1715_run0 : Option (Grid 12) := box27686_28_gram1715_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1715_run0_eq : (box27686_28_gram1707_right.bind (run row27686Orientation.signs 3 0x75a1a4717031)) = box27686_28_gram1715_run0 := by decide +kernel

private theorem box27686_28_gram1715_run : box27686_28_gram1707_right.bind (run row27686Orientation.signs 3 0x75a1a4717031) = box27686_28_gram1715_run0 :=
  box27686_28_gram1715_run0_eq

private def box27686_28_gram1715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1715_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram1715_left : Option (Grid 12) := box27686_28_gram1715_leftRows.map Grid.ofRows
private theorem box27686_28_gram1715_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1715_run0 0 0 3 7 (85645644171039) false = box27686_28_gram1715_left := by decide +kernel

private def box27686_28_gram1715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1715_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram1715_right : Option (Grid 12) := box27686_28_gram1715_rightRows.map Grid.ofRows
private theorem box27686_28_gram1715_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1715_run0 0 0 3 7 (85645644171039) true = box27686_28_gram1715_right := by decide +kernel

private def box27686_28_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1715_left.bind (run row27686Orientation.signs 32 0x6175762161757621984061a581738073a6537653635287a184a097405273817321738073914340313270632084a743a787a3a073a0726072a371537170313270))).map Grid.toRows)
private def box27686_28_gram1716_run0 : Option (Grid 12) := box27686_28_gram1716_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1716_run0_eq : (box27686_28_gram1715_left.bind (run row27686Orientation.signs 32 0x6175762161757621984061a581738073a6537653635287a184a097405273817321738073914340313270632084a743a787a3a073a0726072a371537170313270)) = box27686_28_gram1716_run0 := by decide +kernel

private theorem box27686_28_gram1716_run : box27686_28_gram1715_left.bind (run row27686Orientation.signs 32 0x6175762161757621984061a581738073a6537653635287a184a097405273817321738073914340313270632084a743a787a3a073a0726072a371537170313270) = box27686_28_gram1716_run0 :=
  box27686_28_gram1716_run0_eq

private def box27686_28_gram1716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1716_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1716_left : Option (Grid 12) := box27686_28_gram1716_leftRows.map Grid.ofRows
private theorem box27686_28_gram1716_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1716_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1716_left := by decide +kernel

private def box27686_28_gram1716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1716_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1716_right : Option (Grid 12) := box27686_28_gram1716_rightRows.map Grid.ofRows
private theorem box27686_28_gram1716_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1716_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1716_right := by decide +kernel

private def box27686_28_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1716_left.bind (run row27686Orientation.signs 32 0x826186b996b898b68273817387a19671867176219840974096b898b696756175817380739753914387a184a186715371405195417621984084a743a7617587a381738073507387a175a154a150a1a3717621))).map Grid.toRows)
private def box27686_28_gram1717_run0 : Option (Grid 12) := box27686_28_gram1717_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1717_run0_eq : (box27686_28_gram1716_left.bind (run row27686Orientation.signs 32 0x826186b996b898b68273817387a19671867176219840974096b898b696756175817380739753914387a184a186715371405195417621984084a743a7617587a381738073507387a175a154a150a1a3717621)) = box27686_28_gram1717_run0 := by decide +kernel

private def box27686_28_gram1717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1717_run0.bind (run row27686Orientation.signs 9 0x826186b996b898b68273817387a196718671))).map Grid.toRows)
private def box27686_28_gram1717_run32 : Option (Grid 12) := box27686_28_gram1717_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1717_run32_eq : (box27686_28_gram1717_run0.bind (run row27686Orientation.signs 9 0x826186b996b898b68273817387a196718671)) = box27686_28_gram1717_run32 := by decide +kernel

private theorem box27686_28_gram1717_run : box27686_28_gram1716_left.bind (run row27686Orientation.signs 41 0x826186b996b898b68273817387a19671867176219840974096b898b696756175817380739753914387a184a186715371405195417621984084a743a7617587a381738073507387a175a154a150a1a3717621) = box27686_28_gram1717_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x826186b996b898b68273817387a19671867176219840974096b898b696756175817380739753914387a184a186715371405195417621984084a743a7617587a381738073507387a175a154a150a1a3717621 box27686_28_gram1717_run0_eq (box27686_28_gram1717_run32_eq)

def box27686_28_gram1717 : Tree 12 := .close 41 0x826186b996b898b68273817387a19671867176219840974096b898b696756175817380739753914387a184a186715371405195417621984084a743a7617587a381738073507387a175a154a150a1a3717621
private theorem box27686_28_gram1717_checked : box27686_28_gram1717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1716_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1717_run (by decide +kernel)

private def box27686_28_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1716_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783867195417621984096b898b6967561758173217380739753914387a184a18671537140519541762132a0984096b884a743a7617587a3a2738173a0738073507387a175a154a150a18671a471a3717621))).map Grid.toRows)
private def box27686_28_gram1718_run0 : Option (Grid 12) := box27686_28_gram1718_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1718_run0_eq : (box27686_28_gram1716_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783867195417621984096b898b6967561758173217380739753914387a184a18671537140519541762132a0984096b884a743a7617587a3a2738173a0738073507387a175a154a150a18671a471a3717621)) = box27686_28_gram1718_run0 := by decide +kernel

private def box27686_28_gram1718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1718_run0.bind (run row27686Orientation.signs 13 0x86b996b898b696759783867195417621984096b898b696756175))).map Grid.toRows)
private def box27686_28_gram1718_run32 : Option (Grid 12) := box27686_28_gram1718_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1718_run32_eq : (box27686_28_gram1718_run0.bind (run row27686Orientation.signs 13 0x86b996b898b696759783867195417621984096b898b696756175)) = box27686_28_gram1718_run32 := by decide +kernel

private theorem box27686_28_gram1718_run : box27686_28_gram1716_right.bind (run row27686Orientation.signs 45 0x86b996b898b696759783867195417621984096b898b6967561758173217380739753914387a184a18671537140519541762132a0984096b884a743a7617587a3a2738173a0738073507387a175a154a150a18671a471a3717621) = box27686_28_gram1718_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86b996b898b696759783867195417621984096b898b6967561758173217380739753914387a184a18671537140519541762132a0984096b884a743a7617587a3a2738173a0738073507387a175a154a150a18671a471a3717621 box27686_28_gram1718_run0_eq (box27686_28_gram1718_run32_eq)

def box27686_28_gram1718 : Tree 12 := .close 45 0x86b996b898b696759783867195417621984096b898b6967561758173217380739753914387a184a18671537140519541762132a0984096b884a743a7617587a3a2738173a0738073507387a175a154a150a18671a471a3717621
private theorem box27686_28_gram1718_checked : box27686_28_gram1718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1716_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1718_run (by decide +kernel)

def box27686_28_gram1716 : Tree 12 := .split 32 0x6175762161757621984061a581738073a6537653635287a184a097405273817321738073914340313270632084a743a787a3a073a0726072a371537170313270 1 10 (113325084851051) box27686_28_gram1717 box27686_28_gram1718
private theorem box27686_28_gram1716_checked : box27686_28_gram1716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1715_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1716_run box27686_28_gram1716_left_eq box27686_28_gram1716_right_eq box27686_28_gram1717_checked box27686_28_gram1718_checked

private def box27686_28_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1715_right.bind (run row27686Orientation.signs 18 0x63526372527321737653637284714031327043a787a376536372a072a371537170313270))).map Grid.toRows)
private def box27686_28_gram1719_run0 : Option (Grid 12) := box27686_28_gram1719_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1719_run0_eq : (box27686_28_gram1715_right.bind (run row27686Orientation.signs 18 0x63526372527321737653637284714031327043a787a376536372a072a371537170313270)) = box27686_28_gram1719_run0 := by decide +kernel

private theorem box27686_28_gram1719_run : box27686_28_gram1715_right.bind (run row27686Orientation.signs 18 0x63526372527321737653637284714031327043a787a376536372a072a371537170313270) = box27686_28_gram1719_run0 :=
  box27686_28_gram1719_run0_eq

private def box27686_28_gram1719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1719_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1719_left : Option (Grid 12) := box27686_28_gram1719_leftRows.map Grid.ofRows
private theorem box27686_28_gram1719_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1719_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1719_left := by decide +kernel

private def box27686_28_gram1719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1719_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1719_right : Option (Grid 12) := box27686_28_gram1719_rightRows.map Grid.ofRows
private theorem box27686_28_gram1719_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1719_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1719_right := by decide +kernel

private def box27686_28_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1719_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661758173967186717621984096b861758073975387a184a1867140519541503176219840974061758173914353714051762184a061a587a3a07380735073a653765387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_28_gram1720_run0 : Option (Grid 12) := box27686_28_gram1720_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1720_run0_eq : (box27686_28_gram1719_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b661758173967186717621984096b861758073975387a184a1867140519541503176219840974061758173914353714051762184a061a587a3a07380735073a653765387a175a154a150a1a471a371)) = box27686_28_gram1720_run0 := by decide +kernel

private def box27686_28_gram1720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1720_run0.bind (run row27686Orientation.signs 13 0x70627681608186b996b898b661758173967186717621984096b8))).map Grid.toRows)
private def box27686_28_gram1720_run32 : Option (Grid 12) := box27686_28_gram1720_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1720_run32_eq : (box27686_28_gram1720_run0.bind (run row27686Orientation.signs 13 0x70627681608186b996b898b661758173967186717621984096b8)) = box27686_28_gram1720_run32 := by decide +kernel

private theorem box27686_28_gram1720_run : box27686_28_gram1719_left.bind (run row27686Orientation.signs 45 0x70627681608186b996b898b661758173967186717621984096b861758073975387a184a1867140519541503176219840974061758173914353714051762184a061a587a3a07380735073a653765387a175a154a150a1a471a371) = box27686_28_gram1720_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x70627681608186b996b898b661758173967186717621984096b861758073975387a184a1867140519541503176219840974061758173914353714051762184a061a587a3a07380735073a653765387a175a154a150a1a471a371 box27686_28_gram1720_run0_eq (box27686_28_gram1720_run32_eq)

def box27686_28_gram1720 : Tree 12 := .close 45 0x70627681608186b996b898b661758173967186717621984096b861758073975387a184a1867140519541503176219840974061758173914353714051762184a061a587a3a07380735073a653765387a175a154a150a1a471a371
private theorem box27686_28_gram1720_checked : box27686_28_gram1720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1719_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1720_run (by decide +kernel)

private def box27686_28_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1719_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175867176219840974096b821a7867561758573a27381732173975387a184a140519541854150318621762132a0984021a761a5a2738273817321738073a6539143635287a184a15371405184a032a043a787a3a27352738173a0738073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_28_gram1721_run0 : Option (Grid 12) := box27686_28_gram1721_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1721_run0_eq : (box27686_28_gram1719_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175867176219840974096b821a7867561758573a27381732173975387a184a140519541854150318621762132a0984021a761a5a2738273817321738073a6539143635287a184a15371405184a032a043a787a3a27352738173a0738073507387a175a154a150a1a471a371)) = box27686_28_gram1721_run0 := by decide +kernel

private def box27686_28_gram1721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1721_run0.bind (run row27686Orientation.signs 29 0x70627681608186b996b898b696756175867176219840974096b821a7867561758573a27381732173975387a184a1405195418541503186217621))).map Grid.toRows)
private def box27686_28_gram1721_run32 : Option (Grid 12) := box27686_28_gram1721_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1721_run32_eq : (box27686_28_gram1721_run0.bind (run row27686Orientation.signs 29 0x70627681608186b996b898b696756175867176219840974096b821a7867561758573a27381732173975387a184a1405195418541503186217621)) = box27686_28_gram1721_run32 := by decide +kernel

private theorem box27686_28_gram1721_run : box27686_28_gram1719_right.bind (run row27686Orientation.signs 61 0x70627681608186b996b898b696756175867176219840974096b821a7867561758573a27381732173975387a184a140519541854150318621762132a0984021a761a5a2738273817321738073a6539143635287a184a15371405184a032a043a787a3a27352738173a0738073507387a175a154a150a1a471a371) = box27686_28_gram1721_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x70627681608186b996b898b696756175867176219840974096b821a7867561758573a27381732173975387a184a140519541854150318621762132a0984021a761a5a2738273817321738073a6539143635287a184a15371405184a032a043a787a3a27352738173a0738073507387a175a154a150a1a471a371 box27686_28_gram1721_run0_eq (box27686_28_gram1721_run32_eq)

def box27686_28_gram1721 : Tree 12 := .close 61 0x70627681608186b996b898b696756175867176219840974096b821a7867561758573a27381732173975387a184a140519541854150318621762132a0984021a761a5a2738273817321738073a6539143635287a184a15371405184a032a043a787a3a27352738173a0738073507387a175a154a150a1a471a371
private theorem box27686_28_gram1721_checked : box27686_28_gram1721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1719_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1721_run (by decide +kernel)

def box27686_28_gram1719 : Tree 12 := .split 18 0x63526372527321737653637284714031327043a787a376536372a072a371537170313270 1 10 (113325084851051) box27686_28_gram1720 box27686_28_gram1721
private theorem box27686_28_gram1719_checked : box27686_28_gram1719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1715_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1719_run box27686_28_gram1719_left_eq box27686_28_gram1719_right_eq box27686_28_gram1720_checked box27686_28_gram1721_checked

def box27686_28_gram1715 : Tree 12 := .split 3 0x75a1a4717031 3 7 (85645644171039) box27686_28_gram1716 box27686_28_gram1719
private theorem box27686_28_gram1715_checked : box27686_28_gram1715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1707_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1715_run box27686_28_gram1715_left_eq box27686_28_gram1715_right_eq box27686_28_gram1716_checked box27686_28_gram1719_checked

def box27686_28_gram1707 : Tree 12 := .split 0 0x0 1 7 (-39887057426491) box27686_28_gram1708 box27686_28_gram1715
theorem box27686_28_gram1707_checked : box27686_28_gram1707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1691_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1707_run box27686_28_gram1707_left_eq box27686_28_gram1707_right_eq box27686_28_gram1708_checked box27686_28_gram1715_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

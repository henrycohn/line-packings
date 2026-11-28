module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram1710_run : box27686_19_gram1640_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1640_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1640_right

private def box27686_19_gram1710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1640_right 0 0 1 7 (-83766217020414) false).map Grid.toRows)
private def box27686_19_gram1710_left : Option (Grid 12) := box27686_19_gram1710_leftRows.map Grid.ofRows
private theorem box27686_19_gram1710_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1640_right 0 0 1 7 (-83766217020414) false = box27686_19_gram1710_left := by decide +kernel

private def box27686_19_gram1710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1640_right 0 0 1 7 (-83766217020414) true).map Grid.toRows)
private def box27686_19_gram1710_right : Option (Grid 12) := box27686_19_gram1710_rightRows.map Grid.ofRows
private theorem box27686_19_gram1710_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1640_right 0 0 1 7 (-83766217020414) true = box27686_19_gram1710_right := by decide +kernel

private def box27686_19_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1710_left.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_19_gram1711_run0 : Option (Grid 12) := box27686_19_gram1711_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1711_run0_eq : (box27686_19_gram1710_left.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_19_gram1711_run0 := by decide +kernel

private theorem box27686_19_gram1711_run : box27686_19_gram1710_left.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_19_gram1711_run0 :=
  box27686_19_gram1711_run0_eq

def box27686_19_gram1711 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_19_gram1711_checked : box27686_19_gram1711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1710_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1711_run (by decide +kernel)

private theorem box27686_19_gram1712_run : box27686_19_gram1710_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1710_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1710_right

private def box27686_19_gram1712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1710_right 0 0 3 7 (159904417691896) false).map Grid.toRows)
private def box27686_19_gram1712_left : Option (Grid 12) := box27686_19_gram1712_leftRows.map Grid.ofRows
private theorem box27686_19_gram1712_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1710_right 0 0 3 7 (159904417691896) false = box27686_19_gram1712_left := by decide +kernel

private def box27686_19_gram1712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1710_right 0 0 3 7 (159904417691896) true).map Grid.toRows)
private def box27686_19_gram1712_right : Option (Grid 12) := box27686_19_gram1712_rightRows.map Grid.ofRows
private theorem box27686_19_gram1712_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1710_right 0 0 3 7 (159904417691896) true = box27686_19_gram1712_right := by decide +kernel

private def box27686_19_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1712_left.bind (run row27686Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box27686_19_gram1713_run0 : Option (Grid 12) := box27686_19_gram1713_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1713_run0_eq : (box27686_19_gram1712_left.bind (run row27686Orientation.signs 2 0x32102130)) = box27686_19_gram1713_run0 := by decide +kernel

private theorem box27686_19_gram1713_run : box27686_19_gram1712_left.bind (run row27686Orientation.signs 2 0x32102130) = box27686_19_gram1713_run0 :=
  box27686_19_gram1713_run0_eq

private def box27686_19_gram1713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1713_run0 0 0 1 10 (161577011761072) false).map Grid.toRows)
private def box27686_19_gram1713_left : Option (Grid 12) := box27686_19_gram1713_leftRows.map Grid.ofRows
private theorem box27686_19_gram1713_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1713_run0 0 0 1 10 (161577011761072) false = box27686_19_gram1713_left := by decide +kernel

private def box27686_19_gram1713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1713_run0 0 0 1 10 (161577011761072) true).map Grid.toRows)
private def box27686_19_gram1713_right : Option (Grid 12) := box27686_19_gram1713_rightRows.map Grid.ofRows
private theorem box27686_19_gram1713_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1713_run0 0 0 1 10 (161577011761072) true = box27686_19_gram1713_right := by decide +kernel

private theorem box27686_19_gram1714_run : box27686_19_gram1713_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1713_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1713_left

private def box27686_19_gram1714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1713_left 0 0 1 7 (-53813768720591) false).map Grid.toRows)
private def box27686_19_gram1714_left : Option (Grid 12) := box27686_19_gram1714_leftRows.map Grid.ofRows
private theorem box27686_19_gram1714_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1713_left 0 0 1 7 (-53813768720591) false = box27686_19_gram1714_left := by decide +kernel

private def box27686_19_gram1714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1713_left 0 0 1 7 (-53813768720591) true).map Grid.toRows)
private def box27686_19_gram1714_right : Option (Grid 12) := box27686_19_gram1714_rightRows.map Grid.ofRows
private theorem box27686_19_gram1714_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1713_left 0 0 1 7 (-53813768720591) true = box27686_19_gram1714_right := by decide +kernel

private def box27686_19_gram1715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1714_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531))).map Grid.toRows)
private def box27686_19_gram1715_run0 : Option (Grid 12) := box27686_19_gram1715_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1715_run0_eq : (box27686_19_gram1714_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531)) = box27686_19_gram1715_run0 := by decide +kernel

private theorem box27686_19_gram1715_run : box27686_19_gram1714_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531) = box27686_19_gram1715_run0 :=
  box27686_19_gram1715_run0_eq

def box27686_19_gram1715 : Tree 12 := .close 5 0xa17575a1753171a57531
private theorem box27686_19_gram1715_checked : box27686_19_gram1715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1714_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1715_run (by decide +kernel)

private def box27686_19_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1714_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_19_gram1716_run0 : Option (Grid 12) := box27686_19_gram1716_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1716_run0_eq : (box27686_19_gram1714_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_19_gram1716_run0 := by decide +kernel

private theorem box27686_19_gram1716_run : box27686_19_gram1714_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_19_gram1716_run0 :=
  box27686_19_gram1716_run0_eq

private def box27686_19_gram1716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1716_run0 0 0 3 7 (136115505433924) false).map Grid.toRows)
private def box27686_19_gram1716_left : Option (Grid 12) := box27686_19_gram1716_leftRows.map Grid.ofRows
private theorem box27686_19_gram1716_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1716_run0 0 0 3 7 (136115505433924) false = box27686_19_gram1716_left := by decide +kernel

private def box27686_19_gram1716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1716_run0 0 0 3 7 (136115505433924) true).map Grid.toRows)
private def box27686_19_gram1716_right : Option (Grid 12) := box27686_19_gram1716_rightRows.map Grid.ofRows
private theorem box27686_19_gram1716_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1716_run0 0 0 3 7 (136115505433924) true = box27686_19_gram1716_right := by decide +kernel

private def box27686_19_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1716_left.bind (run row27686Orientation.signs 9 0xa27332102130321021303210213032a7a371))).map Grid.toRows)
private def box27686_19_gram1717_run0 : Option (Grid 12) := box27686_19_gram1717_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1717_run0_eq : (box27686_19_gram1716_left.bind (run row27686Orientation.signs 9 0xa27332102130321021303210213032a7a371)) = box27686_19_gram1717_run0 := by decide +kernel

private theorem box27686_19_gram1717_run : box27686_19_gram1716_left.bind (run row27686Orientation.signs 9 0xa27332102130321021303210213032a7a371) = box27686_19_gram1717_run0 :=
  box27686_19_gram1717_run0_eq

private def box27686_19_gram1717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1717_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
private def box27686_19_gram1717_left : Option (Grid 12) := box27686_19_gram1717_leftRows.map Grid.ofRows
private theorem box27686_19_gram1717_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1717_run0 0 0 1 10 (138624396537688) false = box27686_19_gram1717_left := by decide +kernel

private def box27686_19_gram1717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1717_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
private def box27686_19_gram1717_right : Option (Grid 12) := box27686_19_gram1717_rightRows.map Grid.ofRows
private theorem box27686_19_gram1717_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1717_run0 0 0 1 10 (138624396537688) true = box27686_19_gram1717_right := by decide +kernel

private theorem box27686_19_gram1718_run : box27686_19_gram1717_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1717_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1717_left

private def box27686_19_gram1718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1717_left 0 0 1 7 (-38837544570680) false).map Grid.toRows)
private def box27686_19_gram1718_left : Option (Grid 12) := box27686_19_gram1718_leftRows.map Grid.ofRows
private theorem box27686_19_gram1718_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1717_left 0 0 1 7 (-38837544570680) false = box27686_19_gram1718_left := by decide +kernel

private def box27686_19_gram1718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1717_left 0 0 1 7 (-38837544570680) true).map Grid.toRows)
private def box27686_19_gram1718_right : Option (Grid 12) := box27686_19_gram1718_rightRows.map Grid.ofRows
private theorem box27686_19_gram1718_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1717_left 0 0 1 7 (-38837544570680) true = box27686_19_gram1718_right := by decide +kernel

private def box27686_19_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1718_left.bind (run row27686Orientation.signs 17 0xa27121303210213032104351a051503121305471537132a7504375a1a471a3714371))).map Grid.toRows)
private def box27686_19_gram1719_run0 : Option (Grid 12) := box27686_19_gram1719_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1719_run0_eq : (box27686_19_gram1718_left.bind (run row27686Orientation.signs 17 0xa27121303210213032104351a051503121305471537132a7504375a1a471a3714371)) = box27686_19_gram1719_run0 := by decide +kernel

private theorem box27686_19_gram1719_run : box27686_19_gram1718_left.bind (run row27686Orientation.signs 17 0xa27121303210213032104351a051503121305471537132a7504375a1a471a3714371) = box27686_19_gram1719_run0 :=
  box27686_19_gram1719_run0_eq

private def box27686_19_gram1719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1719_run0 0 0 3 7 (124221049304938) false).map Grid.toRows)
private def box27686_19_gram1719_left : Option (Grid 12) := box27686_19_gram1719_leftRows.map Grid.ofRows
private theorem box27686_19_gram1719_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1719_run0 0 0 3 7 (124221049304938) false = box27686_19_gram1719_left := by decide +kernel

private def box27686_19_gram1719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1719_run0 0 0 3 7 (124221049304938) true).map Grid.toRows)
private def box27686_19_gram1719_right : Option (Grid 12) := box27686_19_gram1719_rightRows.map Grid.ofRows
private theorem box27686_19_gram1719_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1719_run0 0 0 3 7 (124221049304938) true = box27686_19_gram1719_right := by decide +kernel

private def box27686_19_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1719_left.bind (run row27686Orientation.signs 8 0x213032104031213032a78073a3717031))).map Grid.toRows)
private def box27686_19_gram1720_run0 : Option (Grid 12) := box27686_19_gram1720_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1720_run0_eq : (box27686_19_gram1719_left.bind (run row27686Orientation.signs 8 0x213032104031213032a78073a3717031)) = box27686_19_gram1720_run0 := by decide +kernel

private theorem box27686_19_gram1720_run : box27686_19_gram1719_left.bind (run row27686Orientation.signs 8 0x213032104031213032a78073a3717031) = box27686_19_gram1720_run0 :=
  box27686_19_gram1720_run0_eq

private def box27686_19_gram1720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1720_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1720_left : Option (Grid 12) := box27686_19_gram1720_leftRows.map Grid.ofRows
private theorem box27686_19_gram1720_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1720_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1720_left := by decide +kernel

private def box27686_19_gram1720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1720_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1720_right : Option (Grid 12) := box27686_19_gram1720_rightRows.map Grid.ofRows
private theorem box27686_19_gram1720_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1720_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1720_right := by decide +kernel

private def box27686_19_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1720_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762182a0984086b99675617580439571a271762184a09840213061a59753765391434351a051405195415031a62184a03270213063208493807391436152547153715271705140515431602198a032a0a94043a787a3a07375a154a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_19_gram1721_run0 : Option (Grid 12) := box27686_19_gram1721_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1721_run0_eq : (box27686_19_gram1720_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762182a0984086b99675617580439571a271762184a09840213061a59753765391434351a051405195415031a62184a03270213063208493807391436152547153715271705140515431602198a032a0a94043a787a3a07375a154a152a1a471a371a271a051)) = box27686_19_gram1721_run0 := by decide +kernel

private def box27686_19_gram1721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1721_run0.bind (run row27686Orientation.signs 24 0x86b996b898b696718621762182a0984086b99675617580439571a271762184a09840213061a59753765391434351a051))).map Grid.toRows)
private def box27686_19_gram1721_run32 : Option (Grid 12) := box27686_19_gram1721_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1721_run32_eq : (box27686_19_gram1721_run0.bind (run row27686Orientation.signs 24 0x86b996b898b696718621762182a0984086b99675617580439571a271762184a09840213061a59753765391434351a051)) = box27686_19_gram1721_run32 := by decide +kernel

private theorem box27686_19_gram1721_run : box27686_19_gram1720_left.bind (run row27686Orientation.signs 56 0x86b996b898b696718621762182a0984086b99675617580439571a271762184a09840213061a59753765391434351a051405195415031a62184a03270213063208493807391436152547153715271705140515431602198a032a0a94043a787a3a07375a154a152a1a471a371a271a051) = box27686_19_gram1721_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x86b996b898b696718621762182a0984086b99675617580439571a271762184a09840213061a59753765391434351a051405195415031a62184a03270213063208493807391436152547153715271705140515431602198a032a0a94043a787a3a07375a154a152a1a471a371a271a051 box27686_19_gram1721_run0_eq (box27686_19_gram1721_run32_eq)

def box27686_19_gram1721 : Tree 12 := .close 56 0x86b996b898b696718621762182a0984086b99675617580439571a271762184a09840213061a59753765391434351a051405195415031a62184a03270213063208493807391436152547153715271705140515431602198a032a0a94043a787a3a07375a154a152a1a471a371a271a051
private theorem box27686_19_gram1721_checked : box27686_19_gram1721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1720_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1721_run (by decide +kernel)

private def box27686_19_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1720_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_19_gram1722_run0 : Option (Grid 12) := box27686_19_gram1722_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1722_run0_eq : (box27686_19_gram1720_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_19_gram1722_run0 := by decide +kernel

private theorem box27686_19_gram1722_run : box27686_19_gram1720_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_19_gram1722_run0 :=
  box27686_19_gram1722_run0_eq

def box27686_19_gram1722 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_19_gram1722_checked : box27686_19_gram1722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1720_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1722_run (by decide +kernel)

def box27686_19_gram1720 : Tree 12 := .split 8 0x213032104031213032a78073a3717031 1 10 (127148088925996) box27686_19_gram1721 box27686_19_gram1722
private theorem box27686_19_gram1720_checked : box27686_19_gram1720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1719_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1720_run box27686_19_gram1720_left_eq box27686_19_gram1720_right_eq box27686_19_gram1721_checked box27686_19_gram1722_checked

private def box27686_19_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1719_right.bind (run row27686Orientation.signs 32 0x108381a280a2a2718261a0512130321086b998b69675a1756175975375a195715371954154318621762198a082a0a9402130321043a7a375a175a07380739143904387a2615275a1a471a2715271a451a051405154315231503182a08230213043a732a7a375a1758073a371537175317031))).map Grid.toRows)
private def box27686_19_gram1723_run0 : Option (Grid 12) := box27686_19_gram1723_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1723_run0_eq : (box27686_19_gram1719_right.bind (run row27686Orientation.signs 32 0x108381a280a2a2718261a0512130321086b998b69675a1756175975375a195715371954154318621762198a082a0a9402130321043a7a375a175a07380739143904387a2615275a1a471a2715271a451a051405154315231503182a08230213043a732a7a375a1758073a371537175317031)) = box27686_19_gram1723_run0 := by decide +kernel

private def box27686_19_gram1723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1723_run0.bind (run row27686Orientation.signs 25 0x108381a280a2a2718261a0512130321086b998b69675a1756175975375a195715371954154318621762198a082a0a9402130))).map Grid.toRows)
private def box27686_19_gram1723_run32 : Option (Grid 12) := box27686_19_gram1723_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1723_run32_eq : (box27686_19_gram1723_run0.bind (run row27686Orientation.signs 25 0x108381a280a2a2718261a0512130321086b998b69675a1756175975375a195715371954154318621762198a082a0a9402130)) = box27686_19_gram1723_run32 := by decide +kernel

private theorem box27686_19_gram1723_run : box27686_19_gram1719_right.bind (run row27686Orientation.signs 57 0x108381a280a2a2718261a0512130321086b998b69675a1756175975375a195715371954154318621762198a082a0a9402130321043a7a375a175a07380739143904387a2615275a1a471a2715271a451a051405154315231503182a08230213043a732a7a375a1758073a371537175317031) = box27686_19_gram1723_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x108381a280a2a2718261a0512130321086b998b69675a1756175975375a195715371954154318621762198a082a0a9402130321043a7a375a175a07380739143904387a2615275a1a471a2715271a451a051405154315231503182a08230213043a732a7a375a1758073a371537175317031 box27686_19_gram1723_run0_eq (box27686_19_gram1723_run32_eq)

def box27686_19_gram1723 : Tree 12 := .close 57 0x108381a280a2a2718261a0512130321086b998b69675a1756175975375a195715371954154318621762198a082a0a9402130321043a7a375a175a07380739143904387a2615275a1a471a2715271a451a051405154315231503182a08230213043a732a7a375a1758073a371537175317031
private theorem box27686_19_gram1723_checked : box27686_19_gram1723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1719_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1723_run (by decide +kernel)

def box27686_19_gram1719 : Tree 12 := .split 17 0xa27121303210213032104351a051503121305471537132a7504375a1a471a3714371 3 7 (124221049304938) box27686_19_gram1720 box27686_19_gram1723
private theorem box27686_19_gram1719_checked : box27686_19_gram1719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1718_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1719_run box27686_19_gram1719_left_eq box27686_19_gram1719_right_eq box27686_19_gram1720_checked box27686_19_gram1723_checked

private def box27686_19_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1718_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_19_gram1724_run0 : Option (Grid 12) := box27686_19_gram1724_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1724_run0_eq : (box27686_19_gram1718_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371)) = box27686_19_gram1724_run0 := by decide +kernel

private theorem box27686_19_gram1724_run : box27686_19_gram1718_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371) = box27686_19_gram1724_run0 :=
  box27686_19_gram1724_run0_eq

def box27686_19_gram1724 : Tree 12 := .close 12 0x312032a721a7a271a3212130321021a7a271213032a7a371
private theorem box27686_19_gram1724_checked : box27686_19_gram1724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1718_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1724_run (by decide +kernel)

def box27686_19_gram1718 : Tree 12 := .split 0 0x0 1 7 (-38837544570680) box27686_19_gram1719 box27686_19_gram1724
private theorem box27686_19_gram1718_checked : box27686_19_gram1718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1717_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1718_run box27686_19_gram1718_left_eq box27686_19_gram1718_right_eq box27686_19_gram1719_checked box27686_19_gram1724_checked

private def box27686_19_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1717_right.bind (run row27686Orientation.signs 32 0x10a3a372a251a241324152312130321042a732a721a7a273a372a271a4515431a32143212130321042a732a7a273a372a271a45154314231a32143212130321042a732a7a2714231a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a271a3212130321032a7a372a271a3212130321032a7a271a32121303210a2712130321032a7a35143515341213032a754a1a471a351))).map Grid.toRows)
private def box27686_19_gram1725_run0 : Option (Grid 12) := box27686_19_gram1725_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1725_run0_eq : (box27686_19_gram1717_right.bind (run row27686Orientation.signs 32 0x10a3a372a251a241324152312130321042a732a721a7a273a372a271a4515431a32143212130321042a732a7a273a372a271a45154314231a32143212130321042a732a7a2714231a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a271a3212130321032a7a372a271a3212130321032a7a271a32121303210a2712130321032a7a35143515341213032a754a1a471a351)) = box27686_19_gram1725_run0 := by decide +kernel

private def box27686_19_gram1725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1725_run0.bind (run row27686Orientation.signs 32 0x10a3a372a251a241324152312130321042a732a721a7a273a372a271a4515431a32143212130321042a732a7a273a372a271a45154314231a32143212130321042a732a7a2714231a3212130321032a7a271a3212130321043a732a7))).map Grid.toRows)
private def box27686_19_gram1725_run32 : Option (Grid 12) := box27686_19_gram1725_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1725_run32_eq : (box27686_19_gram1725_run0.bind (run row27686Orientation.signs 32 0x10a3a372a251a241324152312130321042a732a721a7a273a372a271a4515431a32143212130321042a732a7a273a372a271a45154314231a32143212130321042a732a7a2714231a3212130321032a7a271a3212130321043a732a7)) = box27686_19_gram1725_run32 := by decide +kernel

private def box27686_19_gram1725_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1725_run32.bind (run row27686Orientation.signs 14 0x10a3a372a251a241324152312130321042a732a721a7a273a372a271))).map Grid.toRows)
private def box27686_19_gram1725_run64 : Option (Grid 12) := box27686_19_gram1725_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1725_run64_eq : (box27686_19_gram1725_run32.bind (run row27686Orientation.signs 14 0x10a3a372a251a241324152312130321042a732a721a7a273a372a271)) = box27686_19_gram1725_run64 := by decide +kernel

private theorem box27686_19_gram1725_run : box27686_19_gram1717_right.bind (run row27686Orientation.signs 78 0x10a3a372a251a241324152312130321042a732a721a7a273a372a271a4515431a32143212130321042a732a7a273a372a271a45154314231a32143212130321042a732a7a2714231a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a271a3212130321032a7a372a271a3212130321032a7a271a32121303210a2712130321032a7a35143515341213032a754a1a471a351) = box27686_19_gram1725_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x10a3a372a251a241324152312130321042a732a721a7a273a372a271a4515431a32143212130321042a732a7a273a372a271a45154314231a32143212130321042a732a7a2714231a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a271a3212130321032a7a372a271a3212130321032a7a271a32121303210a2712130321032a7a35143515341213032a754a1a471a351 box27686_19_gram1725_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x10a3a372a251a241324152312130321042a732a721a7a273a372a271a4515431a32143212130321042a732a7a273a372a271a45154314231a32143212130321042a732a7a2714231a3212130321032a7a271a3212130321043a732a7 box27686_19_gram1725_run32_eq (box27686_19_gram1725_run64_eq))

def box27686_19_gram1725 : Tree 12 := .close 78 0x10a3a372a251a241324152312130321042a732a721a7a273a372a271a4515431a32143212130321042a732a7a273a372a271a45154314231a32143212130321042a732a7a2714231a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a271a3212130321032a7a372a271a3212130321032a7a271a32121303210a2712130321032a7a35143515341213032a754a1a471a351
private theorem box27686_19_gram1725_checked : box27686_19_gram1725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1717_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1725_run (by decide +kernel)

def box27686_19_gram1717 : Tree 12 := .split 9 0xa27332102130321021303210213032a7a371 1 10 (138624396537688) box27686_19_gram1718 box27686_19_gram1725
private theorem box27686_19_gram1717_checked : box27686_19_gram1717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1716_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1717_run box27686_19_gram1717_left_eq box27686_19_gram1717_right_eq box27686_19_gram1718_checked box27686_19_gram1725_checked

private def box27686_19_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1716_right.bind (run row27686Orientation.signs 26 0xa372a2515231a321213032a7a3212130321032a7a271a3212130321032a7a32121303210a2712130321032a7a2732173a3713271))).map Grid.toRows)
private def box27686_19_gram1726_run0 : Option (Grid 12) := box27686_19_gram1726_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1726_run0_eq : (box27686_19_gram1716_right.bind (run row27686Orientation.signs 26 0xa372a2515231a321213032a7a3212130321032a7a271a3212130321032a7a32121303210a2712130321032a7a2732173a3713271)) = box27686_19_gram1726_run0 := by decide +kernel

private theorem box27686_19_gram1726_run : box27686_19_gram1716_right.bind (run row27686Orientation.signs 26 0xa372a2515231a321213032a7a3212130321032a7a271a3212130321032a7a32121303210a2712130321032a7a2732173a3713271) = box27686_19_gram1726_run0 :=
  box27686_19_gram1726_run0_eq

def box27686_19_gram1726 : Tree 12 := .close 26 0xa372a2515231a321213032a7a3212130321032a7a271a3212130321032a7a32121303210a2712130321032a7a2732173a3713271
private theorem box27686_19_gram1726_checked : box27686_19_gram1726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1716_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1726_run (by decide +kernel)

def box27686_19_gram1716 : Tree 12 := .split 1 0x4371 3 7 (136115505433924) box27686_19_gram1717 box27686_19_gram1726
private theorem box27686_19_gram1716_checked : box27686_19_gram1716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1714_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1716_run box27686_19_gram1716_left_eq box27686_19_gram1716_right_eq box27686_19_gram1717_checked box27686_19_gram1726_checked

def box27686_19_gram1714 : Tree 12 := .split 0 0x0 1 7 (-53813768720591) box27686_19_gram1715 box27686_19_gram1716
private theorem box27686_19_gram1714_checked : box27686_19_gram1714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1713_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1714_run box27686_19_gram1714_left_eq box27686_19_gram1714_right_eq box27686_19_gram1715_checked box27686_19_gram1716_checked

private def box27686_19_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1713_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_19_gram1727_run0 : Option (Grid 12) := box27686_19_gram1727_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1727_run0_eq : (box27686_19_gram1713_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_19_gram1727_run0 := by decide +kernel

private theorem box27686_19_gram1727_run : box27686_19_gram1713_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_19_gram1727_run0 :=
  box27686_19_gram1727_run0_eq

def box27686_19_gram1727 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_19_gram1727_checked : box27686_19_gram1727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1713_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1727_run (by decide +kernel)

def box27686_19_gram1713 : Tree 12 := .split 2 0x32102130 1 10 (161577011761072) box27686_19_gram1714 box27686_19_gram1727
private theorem box27686_19_gram1713_checked : box27686_19_gram1713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1712_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1713_run box27686_19_gram1713_left_eq box27686_19_gram1713_right_eq box27686_19_gram1714_checked box27686_19_gram1727_checked

private def box27686_19_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1712_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_19_gram1728_run0 : Option (Grid 12) := box27686_19_gram1728_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1728_run0_eq : (box27686_19_gram1712_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_19_gram1728_run0 := by decide +kernel

private theorem box27686_19_gram1728_run : box27686_19_gram1712_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_19_gram1728_run0 :=
  box27686_19_gram1728_run0_eq

def box27686_19_gram1728 : Tree 12 := .close 1 0x7043
private theorem box27686_19_gram1728_checked : box27686_19_gram1728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1712_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1728_run (by decide +kernel)

def box27686_19_gram1712 : Tree 12 := .split 0 0x0 3 7 (159904417691896) box27686_19_gram1713 box27686_19_gram1728
private theorem box27686_19_gram1712_checked : box27686_19_gram1712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1710_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1712_run box27686_19_gram1712_left_eq box27686_19_gram1712_right_eq box27686_19_gram1713_checked box27686_19_gram1728_checked

def box27686_19_gram1710 : Tree 12 := .split 0 0x0 1 7 (-83766217020414) box27686_19_gram1711 box27686_19_gram1712
theorem box27686_19_gram1710_checked : box27686_19_gram1710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1640_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1710_run box27686_19_gram1710_left_eq box27686_19_gram1710_right_eq box27686_19_gram1711_checked box27686_19_gram1712_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

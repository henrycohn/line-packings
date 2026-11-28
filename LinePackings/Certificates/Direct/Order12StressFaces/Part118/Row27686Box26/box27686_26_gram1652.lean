module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram1652_run : box27686_26_gram1651_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1651_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1651_left

private def box27686_26_gram1652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1651_left 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1652_left : Option (Grid 12) := box27686_26_gram1652_leftRows.map Grid.ofRows
private theorem box27686_26_gram1652_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1651_left 0 0 1 7 (-38946335238856) false = box27686_26_gram1652_left := by decide +kernel

private def box27686_26_gram1652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1651_left 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1652_right : Option (Grid 12) := box27686_26_gram1652_rightRows.map Grid.ofRows
private theorem box27686_26_gram1652_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1651_left 0 0 1 7 (-38946335238856) true = box27686_26_gram1652_right := by decide +kernel

private def box27686_26_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1652_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3716371))).map Grid.toRows)
private def box27686_26_gram1653_run0 : Option (Grid 12) := box27686_26_gram1653_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1653_run0_eq : (box27686_26_gram1652_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3716371)) = box27686_26_gram1653_run0 := by decide +kernel

private theorem box27686_26_gram1653_run : box27686_26_gram1652_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3716371) = box27686_26_gram1653_run0 :=
  box27686_26_gram1653_run0_eq

private def box27686_26_gram1653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1653_run0 0 0 3 7 (96753532718449) false).map Grid.toRows)
private def box27686_26_gram1653_left : Option (Grid 12) := box27686_26_gram1653_leftRows.map Grid.ofRows
private theorem box27686_26_gram1653_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1653_run0 0 0 3 7 (96753532718449) false = box27686_26_gram1653_left := by decide +kernel

private def box27686_26_gram1653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1653_run0 0 0 3 7 (96753532718449) true).map Grid.toRows)
private def box27686_26_gram1653_right : Option (Grid 12) := box27686_26_gram1653_rightRows.map Grid.ofRows
private theorem box27686_26_gram1653_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1653_run0 0 0 3 7 (96753532718449) true = box27686_26_gram1653_right := by decide +kernel

private def box27686_26_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1653_left.bind (run row27686Orientation.signs 16 0x63727653637284a0217380734031327087a38493a073a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram1654_run0 : Option (Grid 12) := box27686_26_gram1654_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1654_run0_eq : (box27686_26_gram1653_left.bind (run row27686Orientation.signs 16 0x63727653637284a0217380734031327087a38493a073a072a371537143717031)) = box27686_26_gram1654_run0 := by decide +kernel

private theorem box27686_26_gram1654_run : box27686_26_gram1653_left.bind (run row27686Orientation.signs 16 0x63727653637284a0217380734031327087a38493a073a072a371537143717031) = box27686_26_gram1654_run0 :=
  box27686_26_gram1654_run0_eq

private def box27686_26_gram1654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1654_run0 0 0 1 10 (101251313512862) false).map Grid.toRows)
private def box27686_26_gram1654_left : Option (Grid 12) := box27686_26_gram1654_leftRows.map Grid.ofRows
private theorem box27686_26_gram1654_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1654_run0 0 0 1 10 (101251313512862) false = box27686_26_gram1654_left := by decide +kernel

private def box27686_26_gram1654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1654_run0 0 0 1 10 (101251313512862) true).map Grid.toRows)
private def box27686_26_gram1654_right : Option (Grid 12) := box27686_26_gram1654_rightRows.map Grid.ofRows
private theorem box27686_26_gram1654_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1654_run0 0 0 1 10 (101251313512862) true = box27686_26_gram1654_right := by decide +kernel

private def box27686_26_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1654_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b8617586737621984061a5978380739753a6537653635287a1954184a0849381935273914363725371984043a7a0738073765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1655_run0 : Option (Grid 12) := box27686_26_gram1655_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1655_run0_eq : (box27686_26_gram1654_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b8617586737621984061a5978380739753a6537653635287a1954184a0849381935273914363725371984043a7a0738073765387a175a154a1a471a371)) = box27686_26_gram1655_run0 := by decide +kernel

private def box27686_26_gram1655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1655_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758671))).map Grid.toRows)
private def box27686_26_gram1655_run32 : Option (Grid 12) := box27686_26_gram1655_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1655_run32_eq : (box27686_26_gram1655_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758671)) = box27686_26_gram1655_run32 := by decide +kernel

private theorem box27686_26_gram1655_run : box27686_26_gram1654_left.bind (run row27686Orientation.signs 37 0x86b996b898b696758671762196b8617586737621984061a5978380739753a6537653635287a1954184a0849381935273914363725371984043a7a0738073765387a175a154a1a471a371) = box27686_26_gram1655_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696758671762196b8617586737621984061a5978380739753a6537653635287a1954184a0849381935273914363725371984043a7a0738073765387a175a154a1a471a371 box27686_26_gram1655_run0_eq (box27686_26_gram1655_run32_eq)

def box27686_26_gram1655 : Tree 12 := .close 37 0x86b996b898b696758671762196b8617586737621984061a5978380739753a6537653635287a1954184a0849381935273914363725371984043a7a0738073765387a175a154a1a471a371
private theorem box27686_26_gram1655_checked : box27686_26_gram1655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1654_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1655_run (by decide +kernel)

private def box27686_26_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1654_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b8617586737621984061a5a653765363529571954184a0819397835273914363725371984043a787a3765375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1656_run0 : Option (Grid 12) := box27686_26_gram1656_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1656_run0_eq : (box27686_26_gram1654_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b8617586737621984061a5a653765363529571954184a0819397835273914363725371984043a787a3765375a154a1a471a371)) = box27686_26_gram1656_run0 := by decide +kernel

private theorem box27686_26_gram1656_run : box27686_26_gram1654_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b8617586737621984061a5a653765363529571954184a0819397835273914363725371984043a787a3765375a154a1a471a371) = box27686_26_gram1656_run0 :=
  box27686_26_gram1656_run0_eq

def box27686_26_gram1656 : Tree 12 := .close 32 0x86b996b898b696758671762196b8617586737621984061a5a653765363529571954184a0819397835273914363725371984043a787a3765375a154a1a471a371
private theorem box27686_26_gram1656_checked : box27686_26_gram1656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1654_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1656_run (by decide +kernel)

def box27686_26_gram1654 : Tree 12 := .split 16 0x63727653637284a0217380734031327087a38493a073a072a371537143717031 1 10 (101251313512862) box27686_26_gram1655 box27686_26_gram1656
private theorem box27686_26_gram1654_checked : box27686_26_gram1654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1653_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1654_run box27686_26_gram1654_left_eq box27686_26_gram1654_right_eq box27686_26_gram1655_checked box27686_26_gram1656_checked

private def box27686_26_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1653_right.bind (run row27686Orientation.signs 3 0x327050737031))).map Grid.toRows)
private def box27686_26_gram1657_run0 : Option (Grid 12) := box27686_26_gram1657_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1657_run0_eq : (box27686_26_gram1653_right.bind (run row27686Orientation.signs 3 0x327050737031)) = box27686_26_gram1657_run0 := by decide +kernel

private theorem box27686_26_gram1657_run : box27686_26_gram1653_right.bind (run row27686Orientation.signs 3 0x327050737031) = box27686_26_gram1657_run0 :=
  box27686_26_gram1657_run0_eq

private def box27686_26_gram1657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1657_run0 0 0 1 10 (101251313512862) false).map Grid.toRows)
private def box27686_26_gram1657_left : Option (Grid 12) := box27686_26_gram1657_leftRows.map Grid.ofRows
private theorem box27686_26_gram1657_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1657_run0 0 0 1 10 (101251313512862) false = box27686_26_gram1657_left := by decide +kernel

private def box27686_26_gram1657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1657_run0 0 0 1 10 (101251313512862) true).map Grid.toRows)
private def box27686_26_gram1657_right : Option (Grid 12) := box27686_26_gram1657_rightRows.map Grid.ofRows
private theorem box27686_26_gram1657_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1657_run0 0 0 1 10 (101251313512862) true = box27686_26_gram1657_right := by decide +kernel

private def box27686_26_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1657_left.bind (run row27686Orientation.signs 17 0x76539840637250315371403184a0849043a7a07380737653637287a175a1a471a371))).map Grid.toRows)
private def box27686_26_gram1658_run0 : Option (Grid 12) := box27686_26_gram1658_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1658_run0_eq : (box27686_26_gram1657_left.bind (run row27686Orientation.signs 17 0x76539840637250315371403184a0849043a7a07380737653637287a175a1a471a371)) = box27686_26_gram1658_run0 := by decide +kernel

private theorem box27686_26_gram1658_run : box27686_26_gram1657_left.bind (run row27686Orientation.signs 17 0x76539840637250315371403184a0849043a7a07380737653637287a175a1a471a371) = box27686_26_gram1658_run0 :=
  box27686_26_gram1658_run0_eq

private def box27686_26_gram1658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1658_run0 0 0 1 7 (-44578356807120) false).map Grid.toRows)
private def box27686_26_gram1658_left : Option (Grid 12) := box27686_26_gram1658_leftRows.map Grid.ofRows
private theorem box27686_26_gram1658_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1658_run0 0 0 1 7 (-44578356807120) false = box27686_26_gram1658_left := by decide +kernel

private def box27686_26_gram1658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1658_run0 0 0 1 7 (-44578356807120) true).map Grid.toRows)
private def box27686_26_gram1658_right : Option (Grid 12) := box27686_26_gram1658_rightRows.map Grid.ofRows
private theorem box27686_26_gram1658_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1658_run0 0 0 1 7 (-44578356807120) true = box27686_26_gram1658_right := by decide +kernel

private def box27686_26_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1658_left.bind (run row27686Orientation.signs 32 0x86b996b89675867595749783867385739843763287a185a1957185715471973184a06370327081938073765391436372a072607287a175a1a47163715371437132717031))).map Grid.toRows)
private def box27686_26_gram1659_run0 : Option (Grid 12) := box27686_26_gram1659_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1659_run0_eq : (box27686_26_gram1658_left.bind (run row27686Orientation.signs 32 0x86b996b89675867595749783867385739843763287a185a1957185715471973184a06370327081938073765391436372a072607287a175a1a47163715371437132717031)) = box27686_26_gram1659_run0 := by decide +kernel

private def box27686_26_gram1659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1659_run0.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_26_gram1659_run32 : Option (Grid 12) := box27686_26_gram1659_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1659_run32_eq : (box27686_26_gram1659_run0.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_26_gram1659_run32 := by decide +kernel

private theorem box27686_26_gram1659_run : box27686_26_gram1658_left.bind (run row27686Orientation.signs 34 0x86b996b89675867595749783867385739843763287a185a1957185715471973184a06370327081938073765391436372a072607287a175a1a47163715371437132717031) = box27686_26_gram1659_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86b996b89675867595749783867385739843763287a185a1957185715471973184a06370327081938073765391436372a072607287a175a1a47163715371437132717031 box27686_26_gram1659_run0_eq (box27686_26_gram1659_run32_eq)

def box27686_26_gram1659 : Tree 12 := .close 34 0x86b996b89675867595749783867385739843763287a185a1957185715471973184a06370327081938073765391436372a072607287a175a1a47163715371437132717031
private theorem box27686_26_gram1659_checked : box27686_26_gram1659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1658_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1659_run (by decide +kernel)

private def box27686_26_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1658_right.bind (run row27686Orientation.signs 32 0x7680762086b960a996b896758675978386738573807397539843763287a15371954184a032a063703270a94043a7a675607587a38193a9838173a0738073765391436372a072607275a154a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram1660_run0 : Option (Grid 12) := box27686_26_gram1660_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1660_run0_eq : (box27686_26_gram1658_right.bind (run row27686Orientation.signs 32 0x7680762086b960a996b896758675978386738573807397539843763287a15371954184a032a063703270a94043a7a675607587a38193a9838173a0738073765391436372a072607275a154a1a471a3716371537143717031)) = box27686_26_gram1660_run0 := by decide +kernel

private def box27686_26_gram1660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1660_run0.bind (run row27686Orientation.signs 12 0x7680762086b960a996b89675867597838673857380739753))).map Grid.toRows)
private def box27686_26_gram1660_run32 : Option (Grid 12) := box27686_26_gram1660_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1660_run32_eq : (box27686_26_gram1660_run0.bind (run row27686Orientation.signs 12 0x7680762086b960a996b89675867597838673857380739753)) = box27686_26_gram1660_run32 := by decide +kernel

private theorem box27686_26_gram1660_run : box27686_26_gram1658_right.bind (run row27686Orientation.signs 44 0x7680762086b960a996b896758675978386738573807397539843763287a15371954184a032a063703270a94043a7a675607587a38193a9838173a0738073765391436372a072607275a154a1a471a3716371537143717031) = box27686_26_gram1660_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x7680762086b960a996b896758675978386738573807397539843763287a15371954184a032a063703270a94043a7a675607587a38193a9838173a0738073765391436372a072607275a154a1a471a3716371537143717031 box27686_26_gram1660_run0_eq (box27686_26_gram1660_run32_eq)

def box27686_26_gram1660 : Tree 12 := .close 44 0x7680762086b960a996b896758675978386738573807397539843763287a15371954184a032a063703270a94043a7a675607587a38193a9838173a0738073765391436372a072607275a154a1a471a3716371537143717031
private theorem box27686_26_gram1660_checked : box27686_26_gram1660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1658_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1660_run (by decide +kernel)

def box27686_26_gram1658 : Tree 12 := .split 17 0x76539840637250315371403184a0849043a7a07380737653637287a175a1a471a371 1 7 (-44578356807120) box27686_26_gram1659 box27686_26_gram1660
private theorem box27686_26_gram1658_checked : box27686_26_gram1658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1657_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1658_run box27686_26_gram1658_left_eq box27686_26_gram1658_right_eq box27686_26_gram1659_checked box27686_26_gram1660_checked

private def box27686_26_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1657_right.bind (run row27686Orientation.signs 19 0x7653637298407653637284a084935341403143a7a07380737653637287a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1661_run0 : Option (Grid 12) := box27686_26_gram1661_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1661_run0_eq : (box27686_26_gram1657_right.bind (run row27686Orientation.signs 19 0x7653637298407653637284a084935341403143a7a07380737653637287a175a154a1a471a371)) = box27686_26_gram1661_run0 := by decide +kernel

private theorem box27686_26_gram1661_run : box27686_26_gram1657_right.bind (run row27686Orientation.signs 19 0x7653637298407653637284a084935341403143a7a07380737653637287a175a154a1a471a371) = box27686_26_gram1661_run0 :=
  box27686_26_gram1661_run0_eq

private def box27686_26_gram1661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1661_run0 0 0 1 7 (-44578356807120) false).map Grid.toRows)
private def box27686_26_gram1661_left : Option (Grid 12) := box27686_26_gram1661_leftRows.map Grid.ofRows
private theorem box27686_26_gram1661_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1661_run0 0 0 1 7 (-44578356807120) false = box27686_26_gram1661_left := by decide +kernel

private def box27686_26_gram1661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1661_run0 0 0 1 7 (-44578356807120) true).map Grid.toRows)
private def box27686_26_gram1661_right : Option (Grid 12) := box27686_26_gram1661_rightRows.map Grid.ofRows
private theorem box27686_26_gram1661_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1661_run0 0 0 1 7 (-44578356807120) true = box27686_26_gram1661_right := by decide +kernel

private def box27686_26_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1661_left.bind (run row27686Orientation.signs 32 0x86b996b8967586759783867385739843763287a185a19541854184a032a06370327060758193a0738073507376539143a072607287a175a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram1662_run0 : Option (Grid 12) := box27686_26_gram1662_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1662_run0_eq : (box27686_26_gram1661_left.bind (run row27686Orientation.signs 32 0x86b996b8967586759783867385739843763287a185a19541854184a032a06370327060758193a0738073507376539143a072607287a175a1a4715471a3716371537143717031)) = box27686_26_gram1662_run0 := by decide +kernel

private def box27686_26_gram1662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1662_run0.bind (run row27686Orientation.signs 3 0x86b996b89675))).map Grid.toRows)
private def box27686_26_gram1662_run32 : Option (Grid 12) := box27686_26_gram1662_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1662_run32_eq : (box27686_26_gram1662_run0.bind (run row27686Orientation.signs 3 0x86b996b89675)) = box27686_26_gram1662_run32 := by decide +kernel

private theorem box27686_26_gram1662_run : box27686_26_gram1661_left.bind (run row27686Orientation.signs 35 0x86b996b8967586759783867385739843763287a185a19541854184a032a06370327060758193a0738073507376539143a072607287a175a1a4715471a3716371537143717031) = box27686_26_gram1662_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b8967586759783867385739843763287a185a19541854184a032a06370327060758193a0738073507376539143a072607287a175a1a4715471a3716371537143717031 box27686_26_gram1662_run0_eq (box27686_26_gram1662_run32_eq)

def box27686_26_gram1662 : Tree 12 := .close 35 0x86b996b8967586759783867385739843763287a185a19541854184a032a06370327060758193a0738073507376539143a072607287a175a1a4715471a3716371537143717031
private theorem box27686_26_gram1662_checked : box27686_26_gram1662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1661_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1662_run (by decide +kernel)

private def box27686_26_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1661_right.bind (run row27686Orientation.signs 32 0x64a06490a6809680648086b960a996b864a5967586759783867385738073a653984390436352763253719541403184a063703270a94032a7a67587a35273a073765391436372a072607275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram1663_run0 : Option (Grid 12) := box27686_26_gram1663_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1663_run0_eq : (box27686_26_gram1661_right.bind (run row27686Orientation.signs 32 0x64a06490a6809680648086b960a996b864a5967586759783867385738073a653984390436352763253719541403184a063703270a94032a7a67587a35273a073765391436372a072607275a1a4715471a3716371537143717031)) = box27686_26_gram1663_run0 := by decide +kernel

private def box27686_26_gram1663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1663_run0.bind (run row27686Orientation.signs 13 0x64a06490a6809680648086b960a996b864a59675867597838673))).map Grid.toRows)
private def box27686_26_gram1663_run32 : Option (Grid 12) := box27686_26_gram1663_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1663_run32_eq : (box27686_26_gram1663_run0.bind (run row27686Orientation.signs 13 0x64a06490a6809680648086b960a996b864a59675867597838673)) = box27686_26_gram1663_run32 := by decide +kernel

private theorem box27686_26_gram1663_run : box27686_26_gram1661_right.bind (run row27686Orientation.signs 45 0x64a06490a6809680648086b960a996b864a5967586759783867385738073a653984390436352763253719541403184a063703270a94032a7a67587a35273a073765391436372a072607275a1a4715471a3716371537143717031) = box27686_26_gram1663_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x64a06490a6809680648086b960a996b864a5967586759783867385738073a653984390436352763253719541403184a063703270a94032a7a67587a35273a073765391436372a072607275a1a4715471a3716371537143717031 box27686_26_gram1663_run0_eq (box27686_26_gram1663_run32_eq)

def box27686_26_gram1663 : Tree 12 := .close 45 0x64a06490a6809680648086b960a996b864a5967586759783867385738073a653984390436352763253719541403184a063703270a94032a7a67587a35273a073765391436372a072607275a1a4715471a3716371537143717031
private theorem box27686_26_gram1663_checked : box27686_26_gram1663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1661_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1663_run (by decide +kernel)

def box27686_26_gram1661 : Tree 12 := .split 19 0x7653637298407653637284a084935341403143a7a07380737653637287a175a154a1a471a371 1 7 (-44578356807120) box27686_26_gram1662 box27686_26_gram1663
private theorem box27686_26_gram1661_checked : box27686_26_gram1661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1657_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1661_run box27686_26_gram1661_left_eq box27686_26_gram1661_right_eq box27686_26_gram1662_checked box27686_26_gram1663_checked

def box27686_26_gram1657 : Tree 12 := .split 3 0x327050737031 1 10 (101251313512862) box27686_26_gram1658 box27686_26_gram1661
private theorem box27686_26_gram1657_checked : box27686_26_gram1657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1653_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1657_run box27686_26_gram1657_left_eq box27686_26_gram1657_right_eq box27686_26_gram1658_checked box27686_26_gram1661_checked

def box27686_26_gram1653 : Tree 12 := .split 5 0x43a775a1a471a3716371 3 7 (96753532718449) box27686_26_gram1654 box27686_26_gram1657
private theorem box27686_26_gram1653_checked : box27686_26_gram1653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1652_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1653_run box27686_26_gram1653_left_eq box27686_26_gram1653_right_eq box27686_26_gram1654_checked box27686_26_gram1657_checked

private def box27686_26_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1652_right.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
private def box27686_26_gram1664_run0 : Option (Grid 12) := box27686_26_gram1664_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1664_run0_eq : (box27686_26_gram1652_right.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_26_gram1664_run0 := by decide +kernel

private theorem box27686_26_gram1664_run : box27686_26_gram1652_right.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_26_gram1664_run0 :=
  box27686_26_gram1664_run0_eq

private def box27686_26_gram1664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1664_run0 0 0 3 7 (96753532718449) false).map Grid.toRows)
private def box27686_26_gram1664_left : Option (Grid 12) := box27686_26_gram1664_leftRows.map Grid.ofRows
private theorem box27686_26_gram1664_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1664_run0 0 0 3 7 (96753532718449) false = box27686_26_gram1664_left := by decide +kernel

private def box27686_26_gram1664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1664_run0 0 0 3 7 (96753532718449) true).map Grid.toRows)
private def box27686_26_gram1664_right : Option (Grid 12) := box27686_26_gram1664_rightRows.map Grid.ofRows
private theorem box27686_26_gram1664_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1664_run0 0 0 3 7 (96753532718449) true = box27686_26_gram1664_right := by decide +kernel

private def box27686_26_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1664_left.bind (run row27686Orientation.signs 13 0x637276536372217340515031327087a35073a072a37153717031))).map Grid.toRows)
private def box27686_26_gram1665_run0 : Option (Grid 12) := box27686_26_gram1665_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1665_run0_eq : (box27686_26_gram1664_left.bind (run row27686Orientation.signs 13 0x637276536372217340515031327087a35073a072a37153717031)) = box27686_26_gram1665_run0 := by decide +kernel

private theorem box27686_26_gram1665_run : box27686_26_gram1664_left.bind (run row27686Orientation.signs 13 0x637276536372217340515031327087a35073a072a37153717031) = box27686_26_gram1665_run0 :=
  box27686_26_gram1665_run0_eq

private def box27686_26_gram1665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1665_run0 0 0 1 10 (101251313512862) false).map Grid.toRows)
private def box27686_26_gram1665_left : Option (Grid 12) := box27686_26_gram1665_leftRows.map Grid.ofRows
private theorem box27686_26_gram1665_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1665_run0 0 0 1 10 (101251313512862) false = box27686_26_gram1665_left := by decide +kernel

private def box27686_26_gram1665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1665_run0 0 0 1 10 (101251313512862) true).map Grid.toRows)
private def box27686_26_gram1665_right : Option (Grid 12) := box27686_26_gram1665_rightRows.map Grid.ofRows
private theorem box27686_26_gram1665_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1665_run0 0 0 1 10 (101251313512862) true = box27686_26_gram1665_right := by decide +kernel

private def box27686_26_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1665_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762196b861759783867176219830617581738073975387a19541762161a5a653765391436352537143a787a3527375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1666_run0 : Option (Grid 12) := box27686_26_gram1666_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1666_run0_eq : (box27686_26_gram1665_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762196b861759783867176219830617581738073975387a19541762161a5a653765391436352537143a787a3527375a154a1a471a371)) = box27686_26_gram1666_run0 := by decide +kernel

private theorem box27686_26_gram1666_run : box27686_26_gram1665_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762196b861759783867176219830617581738073975387a19541762161a5a653765391436352537143a787a3527375a154a1a471a371) = box27686_26_gram1666_run0 :=
  box27686_26_gram1666_run0_eq

def box27686_26_gram1666 : Tree 12 := .close 32 0x86b996b898b696718671762196b861759783867176219830617581738073975387a19541762161a5a653765391436352537143a787a3527375a154a1a471a371
private theorem box27686_26_gram1666_checked : box27686_26_gram1666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1665_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1666_run (by decide +kernel)

private def box27686_26_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1665_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b898b696756175827386717621984096b88675617597838573975384a18671405195417621984061a5817380735073a65376539143635287a185a184a150a15371405184a0849043a787a352738173a0738073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1667_run0 : Option (Grid 12) := box27686_26_gram1667_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1667_run0_eq : (box27686_26_gram1665_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b898b696756175827386717621984096b88675617597838573975384a18671405195417621984061a5817380735073a65376539143635287a185a184a150a15371405184a0849043a787a352738173a0738073507387a175a154a1a471a371)) = box27686_26_gram1667_run0 := by decide +kernel

private def box27686_26_gram1667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1667_run0.bind (run row27686Orientation.signs 25 0x6082807260727681608186718261762186b996b898b696756175827386717621984096b88675617597838573975384a18671))).map Grid.toRows)
private def box27686_26_gram1667_run32 : Option (Grid 12) := box27686_26_gram1667_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1667_run32_eq : (box27686_26_gram1667_run0.bind (run row27686Orientation.signs 25 0x6082807260727681608186718261762186b996b898b696756175827386717621984096b88675617597838573975384a18671)) = box27686_26_gram1667_run32 := by decide +kernel

private theorem box27686_26_gram1667_run : box27686_26_gram1665_right.bind (run row27686Orientation.signs 57 0x6082807260727681608186718261762186b996b898b696756175827386717621984096b88675617597838573975384a18671405195417621984061a5817380735073a65376539143635287a185a184a150a15371405184a0849043a787a352738173a0738073507387a175a154a1a471a371) = box27686_26_gram1667_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x6082807260727681608186718261762186b996b898b696756175827386717621984096b88675617597838573975384a18671405195417621984061a5817380735073a65376539143635287a185a184a150a15371405184a0849043a787a352738173a0738073507387a175a154a1a471a371 box27686_26_gram1667_run0_eq (box27686_26_gram1667_run32_eq)

def box27686_26_gram1667 : Tree 12 := .close 57 0x6082807260727681608186718261762186b996b898b696756175827386717621984096b88675617597838573975384a18671405195417621984061a5817380735073a65376539143635287a185a184a150a15371405184a0849043a787a352738173a0738073507387a175a154a1a471a371
private theorem box27686_26_gram1667_checked : box27686_26_gram1667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1665_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1667_run (by decide +kernel)

def box27686_26_gram1665 : Tree 12 := .split 13 0x637276536372217340515031327087a35073a072a37153717031 1 10 (101251313512862) box27686_26_gram1666 box27686_26_gram1667
private theorem box27686_26_gram1665_checked : box27686_26_gram1665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1664_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1665_run box27686_26_gram1665_left_eq box27686_26_gram1665_right_eq box27686_26_gram1666_checked box27686_26_gram1667_checked

private def box27686_26_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1664_right.bind (run row27686Orientation.signs 12 0x849098302173807376536372327087a3a072a37153717031))).map Grid.toRows)
private def box27686_26_gram1668_run0 : Option (Grid 12) := box27686_26_gram1668_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1668_run0_eq : (box27686_26_gram1664_right.bind (run row27686Orientation.signs 12 0x849098302173807376536372327087a3a072a37153717031)) = box27686_26_gram1668_run0 := by decide +kernel

private theorem box27686_26_gram1668_run : box27686_26_gram1664_right.bind (run row27686Orientation.signs 12 0x849098302173807376536372327087a3a072a37153717031) = box27686_26_gram1668_run0 :=
  box27686_26_gram1668_run0_eq

private def box27686_26_gram1668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1668_run0 0 0 1 10 (101251313512862) false).map Grid.toRows)
private def box27686_26_gram1668_left : Option (Grid 12) := box27686_26_gram1668_leftRows.map Grid.ofRows
private theorem box27686_26_gram1668_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1668_run0 0 0 1 10 (101251313512862) false = box27686_26_gram1668_left := by decide +kernel

private def box27686_26_gram1668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1668_run0 0 0 1 10 (101251313512862) true).map Grid.toRows)
private def box27686_26_gram1668_right : Option (Grid 12) := box27686_26_gram1668_rightRows.map Grid.ofRows
private theorem box27686_26_gram1668_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1668_run0 0 0 1 10 (101251313512862) true = box27686_26_gram1668_right := by decide +kernel

private def box27686_26_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1668_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762186b996b896756175867176216175762161a5a6537653635295419830978352738173807391436372537121a0983043a787a3a273a07380737653637287a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1669_run0 : Option (Grid 12) := box27686_26_gram1669_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1669_run0_eq : (box27686_26_gram1668_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762186b996b896756175867176216175762161a5a6537653635295419830978352738173807391436372537121a0983043a787a3a273a07380737653637287a175a154a1a471a371)) = box27686_26_gram1669_run0 := by decide +kernel

private def box27686_26_gram1669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1669_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967186716371762186b996b89675))).map Grid.toRows)
private def box27686_26_gram1669_run32 : Option (Grid 12) := box27686_26_gram1669_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1669_run32_eq : (box27686_26_gram1669_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967186716371762186b996b89675)) = box27686_26_gram1669_run32 := by decide +kernel

private theorem box27686_26_gram1669_run : box27686_26_gram1668_left.bind (run row27686Orientation.signs 43 0x63b996b8b39898b6967186716371762186b996b896756175867176216175762161a5a6537653635295419830978352738173807391436372537121a0983043a787a3a273a07380737653637287a175a154a1a471a371) = box27686_26_gram1669_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b6967186716371762186b996b896756175867176216175762161a5a6537653635295419830978352738173807391436372537121a0983043a787a3a273a07380737653637287a175a154a1a471a371 box27686_26_gram1669_run0_eq (box27686_26_gram1669_run32_eq)

def box27686_26_gram1669 : Tree 12 := .close 43 0x63b996b8b39898b6967186716371762186b996b896756175867176216175762161a5a6537653635295419830978352738173807391436372537121a0983043a787a3a273a07380737653637287a175a154a1a471a371
private theorem box27686_26_gram1669_checked : box27686_26_gram1669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1668_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1669_run (by decide +kernel)

private def box27686_26_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1668_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617581738671762196b88675617586217621984061a59753a65376536352954184a021a097838573a273827352738073914363725371405143a732a787a3a073507375a154a150a1a471a371))).map Grid.toRows)
private def box27686_26_gram1670_run0 : Option (Grid 12) := box27686_26_gram1670_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1670_run0_eq : (box27686_26_gram1668_right.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617581738671762196b88675617586217621984061a59753a65376536352954184a021a097838573a273827352738073914363725371405143a732a787a3a073507375a154a150a1a471a371)) = box27686_26_gram1670_run0 := by decide +kernel

private def box27686_26_gram1670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1670_run0.bind (run row27686Orientation.signs 11 0x826186b996b898b69675617581738671762196b88675))).map Grid.toRows)
private def box27686_26_gram1670_run32 : Option (Grid 12) := box27686_26_gram1670_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1670_run32_eq : (box27686_26_gram1670_run0.bind (run row27686Orientation.signs 11 0x826186b996b898b69675617581738671762196b88675)) = box27686_26_gram1670_run32 := by decide +kernel

private theorem box27686_26_gram1670_run : box27686_26_gram1668_right.bind (run row27686Orientation.signs 43 0x826186b996b898b69675617581738671762196b88675617586217621984061a59753a65376536352954184a021a097838573a273827352738073914363725371405143a732a787a3a073507375a154a150a1a471a371) = box27686_26_gram1670_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826186b996b898b69675617581738671762196b88675617586217621984061a59753a65376536352954184a021a097838573a273827352738073914363725371405143a732a787a3a073507375a154a150a1a471a371 box27686_26_gram1670_run0_eq (box27686_26_gram1670_run32_eq)

def box27686_26_gram1670 : Tree 12 := .close 43 0x826186b996b898b69675617581738671762196b88675617586217621984061a59753a65376536352954184a021a097838573a273827352738073914363725371405143a732a787a3a073507375a154a150a1a471a371
private theorem box27686_26_gram1670_checked : box27686_26_gram1670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1668_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1670_run (by decide +kernel)

def box27686_26_gram1668 : Tree 12 := .split 12 0x849098302173807376536372327087a3a072a37153717031 1 10 (101251313512862) box27686_26_gram1669 box27686_26_gram1670
private theorem box27686_26_gram1668_checked : box27686_26_gram1668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1664_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1668_run box27686_26_gram1668_left_eq box27686_26_gram1668_right_eq box27686_26_gram1669_checked box27686_26_gram1670_checked

def box27686_26_gram1664 : Tree 12 := .split 2 0x547175a1 3 7 (96753532718449) box27686_26_gram1665 box27686_26_gram1668
private theorem box27686_26_gram1664_checked : box27686_26_gram1664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1652_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1664_run box27686_26_gram1664_left_eq box27686_26_gram1664_right_eq box27686_26_gram1665_checked box27686_26_gram1668_checked

def box27686_26_gram1652 : Tree 12 := .split 0 0x0 1 7 (-38946335238856) box27686_26_gram1653 box27686_26_gram1664
theorem box27686_26_gram1652_checked : box27686_26_gram1652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1651_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1652_run box27686_26_gram1652_left_eq box27686_26_gram1652_right_eq box27686_26_gram1653_checked box27686_26_gram1664_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

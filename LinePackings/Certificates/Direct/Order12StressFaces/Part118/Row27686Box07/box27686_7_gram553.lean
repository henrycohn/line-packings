module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram535_right.bind (run row27686Orientation.signs 2 0x84934371))).map Grid.toRows)
private def box27686_7_gram553_run0 : Option (Grid 12) := box27686_7_gram553_run0Rows.map Grid.ofRows
private theorem box27686_7_gram553_run0_eq : (box27686_7_gram535_right.bind (run row27686Orientation.signs 2 0x84934371)) = box27686_7_gram553_run0 := by decide +kernel

private theorem box27686_7_gram553_run : box27686_7_gram535_right.bind (run row27686Orientation.signs 2 0x84934371) = box27686_7_gram553_run0 :=
  box27686_7_gram553_run0_eq

private def box27686_7_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram553_run0 0 0 1 7 (-40853768433246) false).map Grid.toRows)
private def box27686_7_gram553_left : Option (Grid 12) := box27686_7_gram553_leftRows.map Grid.ofRows
private theorem box27686_7_gram553_left_eq : splitChild? row27686Orientation.signs box27686_7_gram553_run0 0 0 1 7 (-40853768433246) false = box27686_7_gram553_left := by decide +kernel

private def box27686_7_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram553_run0 0 0 1 7 (-40853768433246) true).map Grid.toRows)
private def box27686_7_gram553_right : Option (Grid 12) := box27686_7_gram553_rightRows.map Grid.ofRows
private theorem box27686_7_gram553_right_eq : splitChild? row27686Orientation.signs box27686_7_gram553_run0 0 0 1 7 (-40853768433246) true = box27686_7_gram553_right := by decide +kernel

private def box27686_7_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram553_left.bind (run row27686Orientation.signs 9 0x8174817387a18490984084a78073a4717031))).map Grid.toRows)
private def box27686_7_gram554_run0 : Option (Grid 12) := box27686_7_gram554_run0Rows.map Grid.ofRows
private theorem box27686_7_gram554_run0_eq : (box27686_7_gram553_left.bind (run row27686Orientation.signs 9 0x8174817387a18490984084a78073a4717031)) = box27686_7_gram554_run0 := by decide +kernel

private theorem box27686_7_gram554_run : box27686_7_gram553_left.bind (run row27686Orientation.signs 9 0x8174817387a18490984084a78073a4717031) = box27686_7_gram554_run0 :=
  box27686_7_gram554_run0_eq

def box27686_7_gram554 : Tree 12 := .close 9 0x8174817387a18490984084a78073a4717031
private theorem box27686_7_gram554_checked : box27686_7_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram553_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram554_run (by decide +kernel)

private def box27686_7_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram553_right.bind (run row27686Orientation.signs 6 0x923032707081807370818073))).map Grid.toRows)
private def box27686_7_gram555_run0 : Option (Grid 12) := box27686_7_gram555_run0Rows.map Grid.ofRows
private theorem box27686_7_gram555_run0_eq : (box27686_7_gram553_right.bind (run row27686Orientation.signs 6 0x923032707081807370818073)) = box27686_7_gram555_run0 := by decide +kernel

private theorem box27686_7_gram555_run : box27686_7_gram553_right.bind (run row27686Orientation.signs 6 0x923032707081807370818073) = box27686_7_gram555_run0 :=
  box27686_7_gram555_run0_eq

private def box27686_7_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram555_run0 0 0 1 10 (40853768433245) false).map Grid.toRows)
private def box27686_7_gram555_left : Option (Grid 12) := box27686_7_gram555_leftRows.map Grid.ofRows
private theorem box27686_7_gram555_left_eq : splitChild? row27686Orientation.signs box27686_7_gram555_run0 0 0 1 10 (40853768433245) false = box27686_7_gram555_left := by decide +kernel

private def box27686_7_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram555_run0 0 0 1 10 (40853768433245) true).map Grid.toRows)
private def box27686_7_gram555_right : Option (Grid 12) := box27686_7_gram555_rightRows.map Grid.ofRows
private theorem box27686_7_gram555_right_eq : splitChild? row27686Orientation.signs box27686_7_gram555_run0 0 0 1 10 (40853768433245) true = box27686_7_gram555_right := by decide +kernel

private def box27686_7_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram555_left.bind (run row27686Orientation.signs 9 0x87a17081817380737081765187a175a1a471))).map Grid.toRows)
private def box27686_7_gram556_run0 : Option (Grid 12) := box27686_7_gram556_run0Rows.map Grid.ofRows
private theorem box27686_7_gram556_run0_eq : (box27686_7_gram555_left.bind (run row27686Orientation.signs 9 0x87a17081817380737081765187a175a1a471)) = box27686_7_gram556_run0 := by decide +kernel

private theorem box27686_7_gram556_run : box27686_7_gram555_left.bind (run row27686Orientation.signs 9 0x87a17081817380737081765187a175a1a471) = box27686_7_gram556_run0 :=
  box27686_7_gram556_run0_eq

private def box27686_7_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram556_run0 0 0 3 7 (96699644592924) false).map Grid.toRows)
private def box27686_7_gram556_left : Option (Grid 12) := box27686_7_gram556_leftRows.map Grid.ofRows
private theorem box27686_7_gram556_left_eq : splitChild? row27686Orientation.signs box27686_7_gram556_run0 0 0 3 7 (96699644592924) false = box27686_7_gram556_left := by decide +kernel

private def box27686_7_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram556_run0 0 0 3 7 (96699644592924) true).map Grid.toRows)
private def box27686_7_gram556_right : Option (Grid 12) := box27686_7_gram556_rightRows.map Grid.ofRows
private theorem box27686_7_gram556_right_eq : splitChild? row27686Orientation.signs box27686_7_gram556_run0 0 0 3 7 (96699644592924) true = box27686_7_gram556_right := by decide +kernel

private def box27686_7_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram556_left.bind (run row27686Orientation.signs 9 0x408184734390408184909830847380736372))).map Grid.toRows)
private def box27686_7_gram557_run0 : Option (Grid 12) := box27686_7_gram557_run0Rows.map Grid.ofRows
private theorem box27686_7_gram557_run0_eq : (box27686_7_gram556_left.bind (run row27686Orientation.signs 9 0x408184734390408184909830847380736372)) = box27686_7_gram557_run0 := by decide +kernel

private theorem box27686_7_gram557_run : box27686_7_gram556_left.bind (run row27686Orientation.signs 9 0x408184734390408184909830847380736372) = box27686_7_gram557_run0 :=
  box27686_7_gram557_run0_eq

private def box27686_7_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram557_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram557_left : Option (Grid 12) := box27686_7_gram557_leftRows.map Grid.ofRows
private theorem box27686_7_gram557_left_eq : splitChild? row27686Orientation.signs box27686_7_gram557_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram557_left := by decide +kernel

private def box27686_7_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram557_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram557_right : Option (Grid 12) := box27686_7_gram557_rightRows.map Grid.ofRows
private theorem box27686_7_gram557_right_eq : splitChild? row27686Orientation.signs box27686_7_gram557_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram557_right := by decide +kernel

private def box27686_7_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram557_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_7_gram558_run0 : Option (Grid 12) := box27686_7_gram558_run0Rows.map Grid.ofRows
private theorem box27686_7_gram558_run0_eq : (box27686_7_gram557_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_7_gram558_run0 := by decide +kernel

private theorem box27686_7_gram558_run : box27686_7_gram557_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_7_gram558_run0 :=
  box27686_7_gram558_run0_eq

def box27686_7_gram558 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_7_gram558_checked : box27686_7_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram557_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram558_run (by decide +kernel)

private def box27686_7_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram557_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b253b3a8b586528685738273864064a521738073a6536372607287a184a1408154715371854175413270527381738073765387a175a184a1a4715471a37170318490))).map Grid.toRows)
private def box27686_7_gram559_run0 : Option (Grid 12) := box27686_7_gram559_run0Rows.map Grid.ofRows
private theorem box27686_7_gram559_run0_eq : (box27686_7_gram557_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b253b3a8b586528685738273864064a521738073a6536372607287a184a1408154715371854175413270527381738073765387a175a184a1a4715471a37170318490)) = box27686_7_gram559_run0 := by decide +kernel

private def box27686_7_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram559_run0.bind (run row27686Orientation.signs 5 0x32103287218782b6b253))).map Grid.toRows)
private def box27686_7_gram559_run32 : Option (Grid 12) := box27686_7_gram559_run32Rows.map Grid.ofRows
private theorem box27686_7_gram559_run32_eq : (box27686_7_gram559_run0.bind (run row27686Orientation.signs 5 0x32103287218782b6b253)) = box27686_7_gram559_run32 := by decide +kernel

private theorem box27686_7_gram559_run : box27686_7_gram557_right.bind (run row27686Orientation.signs 37 0x32103287218782b6b253b3a8b586528685738273864064a521738073a6536372607287a184a1408154715371854175413270527381738073765387a175a184a1a4715471a37170318490) = box27686_7_gram559_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x32103287218782b6b253b3a8b586528685738273864064a521738073a6536372607287a184a1408154715371854175413270527381738073765387a175a184a1a4715471a37170318490 box27686_7_gram559_run0_eq (box27686_7_gram559_run32_eq)

def box27686_7_gram559 : Tree 12 := .close 37 0x32103287218782b6b253b3a8b586528685738273864064a521738073a6536372607287a184a1408154715371854175413270527381738073765387a175a184a1a4715471a37170318490
private theorem box27686_7_gram559_checked : box27686_7_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram557_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram559_run (by decide +kernel)

def box27686_7_gram557 : Tree 12 := .split 9 0x408184734390408184909830847380736372 1 7 (-29110064266603) box27686_7_gram558 box27686_7_gram559
private theorem box27686_7_gram557_checked : box27686_7_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram556_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram557_run box27686_7_gram557_left_eq box27686_7_gram557_right_eq box27686_7_gram558_checked box27686_7_gram559_checked

private def box27686_7_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram556_right.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81ba71a271b190b7802180b098608782b6b253b062763263708640b29763876087b586528664a5a6536372763282a1b78192a0864063b996b864a5a974b1939783b18385738273a65387a184a154a1a481a27185418490637032708640b3982173765363726072a0817081408164519831903180318490327098409183b083527381737653637287a184a154a1708140818031849091803270b3a8a983b78384738173a0738073765363729871a371973170313270))).map Grid.toRows)
private def box27686_7_gram560_run0 : Option (Grid 12) := box27686_7_gram560_run0Rows.map Grid.ofRows
private theorem box27686_7_gram560_run0_eq : (box27686_7_gram556_right.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81ba71a271b190b7802180b098608782b6b253b062763263708640b29763876087b586528664a5a6536372763282a1b78192a0864063b996b864a5a974b1939783b18385738273a65387a184a154a1a481a27185418490637032708640b3982173765363726072a0817081408164519831903180318490327098409183b083527381737653637287a184a154a1708140818031849091803270b3a8a983b78384738173a0738073765363729871a371973170313270)) = box27686_7_gram560_run0 := by decide +kernel

private def box27686_7_gram560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram560_run0.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81ba71a271b190b7802180b098608782b6b253b062763263708640b29763876087b586528664a5a6536372763282a1b78192a0864063b996b864a5a974b1939783b18385738273a65387a184a154a1a481a27185418490637032708640b3982173765363726072a081708140816451983190318031))).map Grid.toRows)
private def box27686_7_gram560_run32 : Option (Grid 12) := box27686_7_gram560_run32Rows.map Grid.ofRows
private theorem box27686_7_gram560_run32_eq : (box27686_7_gram560_run0.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81ba71a271b190b7802180b098608782b6b253b062763263708640b29763876087b586528664a5a6536372763282a1b78192a0864063b996b864a5a974b1939783b18385738273a65387a184a154a1a481a27185418490637032708640b3982173765363726072a081708140816451983190318031)) = box27686_7_gram560_run32 := by decide +kernel

private def box27686_7_gram560_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram560_run32.bind (run row27686Orientation.signs 30 0x90b8b062b2a1ba81ba71a271b190b7802180b098608782b6b253b062763263708640b29763876087b586528664a5a6536372763282a1b78192a08640))).map Grid.toRows)
private def box27686_7_gram560_run64 : Option (Grid 12) := box27686_7_gram560_run64Rows.map Grid.ofRows
private theorem box27686_7_gram560_run64_eq : (box27686_7_gram560_run32.bind (run row27686Orientation.signs 30 0x90b8b062b2a1ba81ba71a271b190b7802180b098608782b6b253b062763263708640b29763876087b586528664a5a6536372763282a1b78192a08640)) = box27686_7_gram560_run64 := by decide +kernel

private theorem box27686_7_gram560_run : box27686_7_gram556_right.bind (run row27686Orientation.signs 94 0x90b8b062b2a1ba81ba71a271b190b7802180b098608782b6b253b062763263708640b29763876087b586528664a5a6536372763282a1b78192a0864063b996b864a5a974b1939783b18385738273a65387a184a154a1a481a27185418490637032708640b3982173765363726072a0817081408164519831903180318490327098409183b083527381737653637287a184a154a1708140818031849091803270b3a8a983b78384738173a0738073765363729871a371973170313270) = box27686_7_gram560_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x90b8b062b2a1ba81ba71a271b190b7802180b098608782b6b253b062763263708640b29763876087b586528664a5a6536372763282a1b78192a0864063b996b864a5a974b1939783b18385738273a65387a184a154a1a481a27185418490637032708640b3982173765363726072a0817081408164519831903180318490327098409183b083527381737653637287a184a154a1708140818031849091803270b3a8a983b78384738173a0738073765363729871a371973170313270 box27686_7_gram560_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x90b8b062b2a1ba81ba71a271b190b7802180b098608782b6b253b062763263708640b29763876087b586528664a5a6536372763282a1b78192a0864063b996b864a5a974b1939783b18385738273a65387a184a154a1a481a27185418490637032708640b3982173765363726072a081708140816451983190318031 box27686_7_gram560_run32_eq (box27686_7_gram560_run64_eq))

def box27686_7_gram560 : Tree 12 := .close 94 0x90b8b062b2a1ba81ba71a271b190b7802180b098608782b6b253b062763263708640b29763876087b586528664a5a6536372763282a1b78192a0864063b996b864a5a974b1939783b18385738273a65387a184a154a1a481a27185418490637032708640b3982173765363726072a0817081408164519831903180318490327098409183b083527381737653637287a184a154a1708140818031849091803270b3a8a983b78384738173a0738073765363729871a371973170313270
private theorem box27686_7_gram560_checked : box27686_7_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram556_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram560_run (by decide +kernel)

def box27686_7_gram556 : Tree 12 := .split 9 0x87a17081817380737081765187a175a1a471 3 7 (96699644592924) box27686_7_gram557 box27686_7_gram560
private theorem box27686_7_gram556_checked : box27686_7_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram555_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram556_run box27686_7_gram556_left_eq box27686_7_gram556_right_eq box27686_7_gram557_checked box27686_7_gram560_checked

private theorem box27686_7_gram561_run : box27686_7_gram555_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram555_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram555_right

private def box27686_7_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram555_right 0 0 3 7 (96699644592924) false).map Grid.toRows)
private def box27686_7_gram561_left : Option (Grid 12) := box27686_7_gram561_leftRows.map Grid.ofRows
private theorem box27686_7_gram561_left_eq : splitChild? row27686Orientation.signs box27686_7_gram555_right 0 0 3 7 (96699644592924) false = box27686_7_gram561_left := by decide +kernel

private def box27686_7_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram555_right 0 0 3 7 (96699644592924) true).map Grid.toRows)
private def box27686_7_gram561_right : Option (Grid 12) := box27686_7_gram561_rightRows.map Grid.ofRows
private theorem box27686_7_gram561_right_eq : splitChild? row27686Orientation.signs box27686_7_gram555_right 0 0 3 7 (96699644592924) true = box27686_7_gram561_right := by decide +kernel

private def box27686_7_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram561_left.bind (run row27686Orientation.signs 3 0x983081738073))).map Grid.toRows)
private def box27686_7_gram562_run0 : Option (Grid 12) := box27686_7_gram562_run0Rows.map Grid.ofRows
private theorem box27686_7_gram562_run0_eq : (box27686_7_gram561_left.bind (run row27686Orientation.signs 3 0x983081738073)) = box27686_7_gram562_run0 := by decide +kernel

private theorem box27686_7_gram562_run : box27686_7_gram561_left.bind (run row27686Orientation.signs 3 0x983081738073) = box27686_7_gram562_run0 :=
  box27686_7_gram562_run0_eq

private def box27686_7_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram562_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram562_left : Option (Grid 12) := box27686_7_gram562_leftRows.map Grid.ofRows
private theorem box27686_7_gram562_left_eq : splitChild? row27686Orientation.signs box27686_7_gram562_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram562_left := by decide +kernel

private def box27686_7_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram562_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram562_right : Option (Grid 12) := box27686_7_gram562_rightRows.map Grid.ofRows
private theorem box27686_7_gram562_right_eq : splitChild? row27686Orientation.signs box27686_7_gram562_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram562_right := by decide +kernel

private def box27686_7_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram562_left.bind (run row27686Orientation.signs 23 0x98719741719491748193978391838173984387a184a1987143719731918084a743a791749783817387a1a471a371))).map Grid.toRows)
private def box27686_7_gram563_run0 : Option (Grid 12) := box27686_7_gram563_run0Rows.map Grid.ofRows
private theorem box27686_7_gram563_run0_eq : (box27686_7_gram562_left.bind (run row27686Orientation.signs 23 0x98719741719491748193978391838173984387a184a1987143719731918084a743a791749783817387a1a471a371)) = box27686_7_gram563_run0 := by decide +kernel

private theorem box27686_7_gram563_run : box27686_7_gram562_left.bind (run row27686Orientation.signs 23 0x98719741719491748193978391838173984387a184a1987143719731918084a743a791749783817387a1a471a371) = box27686_7_gram563_run0 :=
  box27686_7_gram563_run0_eq

def box27686_7_gram563 : Tree 12 := .close 23 0x98719741719491748193978391838173984387a184a1987143719731918084a743a791749783817387a1a471a371
private theorem box27686_7_gram563_checked : box27686_7_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram562_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram563_run (by decide +kernel)

private def box27686_7_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram562_right.bind (run row27686Orientation.signs 16 0x607276536320607284737653637285715371849032709830807387a175a17031))).map Grid.toRows)
private def box27686_7_gram564_run0 : Option (Grid 12) := box27686_7_gram564_run0Rows.map Grid.ofRows
private theorem box27686_7_gram564_run0_eq : (box27686_7_gram562_right.bind (run row27686Orientation.signs 16 0x607276536320607284737653637285715371849032709830807387a175a17031)) = box27686_7_gram564_run0 := by decide +kernel

private theorem box27686_7_gram564_run : box27686_7_gram562_right.bind (run row27686Orientation.signs 16 0x607276536320607284737653637285715371849032709830807387a175a17031) = box27686_7_gram564_run0 :=
  box27686_7_gram564_run0_eq

private def box27686_7_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram564_run0 0 0 1 10 (52597472599888) false).map Grid.toRows)
private def box27686_7_gram564_left : Option (Grid 12) := box27686_7_gram564_leftRows.map Grid.ofRows
private theorem box27686_7_gram564_left_eq : splitChild? row27686Orientation.signs box27686_7_gram564_run0 0 0 1 10 (52597472599888) false = box27686_7_gram564_left := by decide +kernel

private def box27686_7_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram564_run0 0 0 1 10 (52597472599888) true).map Grid.toRows)
private def box27686_7_gram564_right : Option (Grid 12) := box27686_7_gram564_rightRows.map Grid.ofRows
private theorem box27686_7_gram564_right_eq : splitChild? row27686Orientation.signs box27686_7_gram564_run0 0 0 1 10 (52597472599888) true = box27686_7_gram564_right := by decide +kernel

private def box27686_7_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram564_left.bind (run row27686Orientation.signs 32 0x98b6867396536352763287a19541637096b8638760875286607276329840864063a864a59183827352738173a6536372607287a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_7_gram565_run0 : Option (Grid 12) := box27686_7_gram565_run0Rows.map Grid.ofRows
private theorem box27686_7_gram565_run0_eq : (box27686_7_gram564_left.bind (run row27686Orientation.signs 32 0x98b6867396536352763287a19541637096b8638760875286607276329840864063a864a59183827352738173a6536372607287a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a371)) = box27686_7_gram565_run0 := by decide +kernel

private def box27686_7_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram565_run0.bind (run row27686Orientation.signs 17 0x98b6867396536352763287a19541637096b8638760875286607276329840864063a8))).map Grid.toRows)
private def box27686_7_gram565_run32 : Option (Grid 12) := box27686_7_gram565_run32Rows.map Grid.ofRows
private theorem box27686_7_gram565_run32_eq : (box27686_7_gram565_run0.bind (run row27686Orientation.signs 17 0x98b6867396536352763287a19541637096b8638760875286607276329840864063a8)) = box27686_7_gram565_run32 := by decide +kernel

private theorem box27686_7_gram565_run : box27686_7_gram564_left.bind (run row27686Orientation.signs 49 0x98b6867396536352763287a19541637096b8638760875286607276329840864063a864a59183827352738173a6536372607287a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a371) = box27686_7_gram565_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b6867396536352763287a19541637096b8638760875286607276329840864063a864a59183827352738173a6536372607287a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a371 box27686_7_gram565_run0_eq (box27686_7_gram565_run32_eq)

def box27686_7_gram565 : Tree 12 := .close 49 0x98b6867396536352763287a19541637096b8638760875286607276329840864063a864a59183827352738173a6536372607287a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a371
private theorem box27686_7_gram565_checked : box27686_7_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram564_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram565_run (by decide +kernel)

private def box27686_7_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram564_right.bind (run row27686Orientation.signs 32 0x106363726072706276327681608163106387618760876175763287a163a8a68585738173a653635287a185a18640527381738073607287a184a140815371645164a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_7_gram566_run0 : Option (Grid 12) := box27686_7_gram566_run0Rows.map Grid.ofRows
private theorem box27686_7_gram566_run0_eq : (box27686_7_gram564_right.bind (run row27686Orientation.signs 32 0x106363726072706276327681608163106387618760876175763287a163a8a68585738173a653635287a185a18640527381738073607287a184a140815371645164a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320)) = box27686_7_gram566_run0 := by decide +kernel

private def box27686_7_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram566_run0.bind (run row27686Orientation.signs 16 0x106363726072706276327681608163106387618760876175763287a163a8a685))).map Grid.toRows)
private def box27686_7_gram566_run32 : Option (Grid 12) := box27686_7_gram566_run32Rows.map Grid.ofRows
private theorem box27686_7_gram566_run32_eq : (box27686_7_gram566_run0.bind (run row27686Orientation.signs 16 0x106363726072706276327681608163106387618760876175763287a163a8a685)) = box27686_7_gram566_run32 := by decide +kernel

private theorem box27686_7_gram566_run : box27686_7_gram564_right.bind (run row27686Orientation.signs 48 0x106363726072706276327681608163106387618760876175763287a163a8a68585738173a653635287a185a18640527381738073607287a184a140815371645164a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320) = box27686_7_gram566_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x106363726072706276327681608163106387618760876175763287a163a8a68585738173a653635287a185a18640527381738073607287a184a140815371645164a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320 box27686_7_gram566_run0_eq (box27686_7_gram566_run32_eq)

def box27686_7_gram566 : Tree 12 := .close 48 0x106363726072706276327681608163106387618760876175763287a163a8a68585738173a653635287a185a18640527381738073607287a184a140815371645164a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320
private theorem box27686_7_gram566_checked : box27686_7_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram564_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram566_run (by decide +kernel)

def box27686_7_gram564 : Tree 12 := .split 16 0x607276536320607284737653637285715371849032709830807387a175a17031 1 10 (52597472599888) box27686_7_gram565 box27686_7_gram566
private theorem box27686_7_gram564_checked : box27686_7_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram562_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram564_run box27686_7_gram564_left_eq box27686_7_gram564_right_eq box27686_7_gram565_checked box27686_7_gram566_checked

def box27686_7_gram562 : Tree 12 := .split 3 0x983081738073 1 7 (-29110064266603) box27686_7_gram563 box27686_7_gram564
private theorem box27686_7_gram562_checked : box27686_7_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram561_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram562_run box27686_7_gram562_left_eq box27686_7_gram562_right_eq box27686_7_gram563_checked box27686_7_gram564_checked

private def box27686_7_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram561_right.bind (run row27686Orientation.signs 25 0x4081847343904081847398314390b78391838173807387a1708140818490983084738173807387a191809830817380737031))).map Grid.toRows)
private def box27686_7_gram567_run0 : Option (Grid 12) := box27686_7_gram567_run0Rows.map Grid.ofRows
private theorem box27686_7_gram567_run0_eq : (box27686_7_gram561_right.bind (run row27686Orientation.signs 25 0x4081847343904081847398314390b78391838173807387a1708140818490983084738173807387a191809830817380737031)) = box27686_7_gram567_run0 := by decide +kernel

private theorem box27686_7_gram567_run : box27686_7_gram561_right.bind (run row27686Orientation.signs 25 0x4081847343904081847398314390b78391838173807387a1708140818490983084738173807387a191809830817380737031) = box27686_7_gram567_run0 :=
  box27686_7_gram567_run0_eq

private def box27686_7_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram567_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram567_left : Option (Grid 12) := box27686_7_gram567_leftRows.map Grid.ofRows
private theorem box27686_7_gram567_left_eq : splitChild? row27686Orientation.signs box27686_7_gram567_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram567_left := by decide +kernel

private def box27686_7_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram567_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram567_right : Option (Grid 12) := box27686_7_gram567_rightRows.map Grid.ofRows
private theorem box27686_7_gram567_right_eq : splitChild? row27686Orientation.signs box27686_7_gram567_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram567_right := by decide +kernel

private def box27686_7_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram567_left.bind (run row27686Orientation.signs 14 0x9871974171849174817497839183817387a184a19871a47197418490))).map Grid.toRows)
private def box27686_7_gram568_run0 : Option (Grid 12) := box27686_7_gram568_run0Rows.map Grid.ofRows
private theorem box27686_7_gram568_run0_eq : (box27686_7_gram567_left.bind (run row27686Orientation.signs 14 0x9871974171849174817497839183817387a184a19871a47197418490)) = box27686_7_gram568_run0 := by decide +kernel

private theorem box27686_7_gram568_run : box27686_7_gram567_left.bind (run row27686Orientation.signs 14 0x9871974171849174817497839183817387a184a19871a47197418490) = box27686_7_gram568_run0 :=
  box27686_7_gram568_run0_eq

def box27686_7_gram568 : Tree 12 := .close 14 0x9871974171849174817497839183817387a184a19871a47197418490
private theorem box27686_7_gram568_checked : box27686_7_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram567_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram568_run (by decide +kernel)

private def box27686_7_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram567_right.bind (run row27686Orientation.signs 19 0x607276536320b08321734081857153713270b3a8a073607275a184a1a471a371765197317031))).map Grid.toRows)
private def box27686_7_gram569_run0 : Option (Grid 12) := box27686_7_gram569_run0Rows.map Grid.ofRows
private theorem box27686_7_gram569_run0_eq : (box27686_7_gram567_right.bind (run row27686Orientation.signs 19 0x607276536320b08321734081857153713270b3a8a073607275a184a1a471a371765197317031)) = box27686_7_gram569_run0 := by decide +kernel

private theorem box27686_7_gram569_run : box27686_7_gram567_right.bind (run row27686Orientation.signs 19 0x607276536320b08321734081857153713270b3a8a073607275a184a1a471a371765197317031) = box27686_7_gram569_run0 :=
  box27686_7_gram569_run0_eq

private def box27686_7_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram569_run0 0 0 1 10 (52597472599888) false).map Grid.toRows)
private def box27686_7_gram569_left : Option (Grid 12) := box27686_7_gram569_leftRows.map Grid.ofRows
private theorem box27686_7_gram569_left_eq : splitChild? row27686Orientation.signs box27686_7_gram569_run0 0 0 1 10 (52597472599888) false = box27686_7_gram569_left := by decide +kernel

private def box27686_7_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram569_run0 0 0 1 10 (52597472599888) true).map Grid.toRows)
private def box27686_7_gram569_right : Option (Grid 12) := box27686_7_gram569_rightRows.map Grid.ofRows
private theorem box27686_7_gram569_right_eq : splitChild? row27686Orientation.signs box27686_7_gram569_run0 0 0 1 10 (52597472599888) true = box27686_7_gram569_right := by decide +kernel

private def box27686_7_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram569_left.bind (run row27686Orientation.signs 32 0x82b68675b25376328271218063706387608782b6b58652866072763263703270864063b960a996b8b398b29764a5a974978381738073a6537653607287a185a1b781a08170814081537164519831973192a08490b180637098408640b09864a561a5a685a974b193a983978391838573827352738173a0738073a6537653b06287a185a175a184a154a1a081a471a371a2716320))).map Grid.toRows)
private def box27686_7_gram570_run0 : Option (Grid 12) := box27686_7_gram570_run0Rows.map Grid.ofRows
private theorem box27686_7_gram570_run0_eq : (box27686_7_gram569_left.bind (run row27686Orientation.signs 32 0x82b68675b25376328271218063706387608782b6b58652866072763263703270864063b960a996b8b398b29764a5a974978381738073a6537653607287a185a1b781a08170814081537164519831973192a08490b180637098408640b09864a561a5a685a974b193a983978391838573827352738173a0738073a6537653b06287a185a175a184a154a1a081a471a371a2716320)) = box27686_7_gram570_run0 := by decide +kernel

private def box27686_7_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram570_run0.bind (run row27686Orientation.signs 32 0x82b68675b25376328271218063706387608782b6b58652866072763263703270864063b960a996b8b398b29764a5a974978381738073a6537653607287a185a1b781a08170814081537164519831973192a08490))).map Grid.toRows)
private def box27686_7_gram570_run32 : Option (Grid 12) := box27686_7_gram570_run32Rows.map Grid.ofRows
private theorem box27686_7_gram570_run32_eq : (box27686_7_gram570_run0.bind (run row27686Orientation.signs 32 0x82b68675b25376328271218063706387608782b6b58652866072763263703270864063b960a996b8b398b29764a5a974978381738073a6537653607287a185a1b781a08170814081537164519831973192a08490)) = box27686_7_gram570_run32 := by decide +kernel

private def box27686_7_gram570_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram570_run32.bind (run row27686Orientation.signs 10 0x82b68675b25376328271218063706387608782b6))).map Grid.toRows)
private def box27686_7_gram570_run64 : Option (Grid 12) := box27686_7_gram570_run64Rows.map Grid.ofRows
private theorem box27686_7_gram570_run64_eq : (box27686_7_gram570_run32.bind (run row27686Orientation.signs 10 0x82b68675b25376328271218063706387608782b6)) = box27686_7_gram570_run64 := by decide +kernel

private theorem box27686_7_gram570_run : box27686_7_gram569_left.bind (run row27686Orientation.signs 74 0x82b68675b25376328271218063706387608782b6b58652866072763263703270864063b960a996b8b398b29764a5a974978381738073a6537653607287a185a1b781a08170814081537164519831973192a08490b180637098408640b09864a561a5a685a974b193a983978391838573827352738173a0738073a6537653b06287a185a175a184a154a1a081a471a371a2716320) = box27686_7_gram570_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x82b68675b25376328271218063706387608782b6b58652866072763263703270864063b960a996b8b398b29764a5a974978381738073a6537653607287a185a1b781a08170814081537164519831973192a08490b180637098408640b09864a561a5a685a974b193a983978391838573827352738173a0738073a6537653b06287a185a175a184a154a1a081a471a371a2716320 box27686_7_gram570_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x82b68675b25376328271218063706387608782b6b58652866072763263703270864063b960a996b8b398b29764a5a974978381738073a6537653607287a185a1b781a08170814081537164519831973192a08490 box27686_7_gram570_run32_eq (box27686_7_gram570_run64_eq))

def box27686_7_gram570 : Tree 12 := .close 74 0x82b68675b25376328271218063706387608782b6b58652866072763263703270864063b960a996b8b398b29764a5a974978381738073a6537653607287a185a1b781a08170814081537164519831973192a08490b180637098408640b09864a561a5a685a974b193a983978391838573827352738173a0738073a6537653b06287a185a175a184a154a1a081a471a371a2716320
private theorem box27686_7_gram570_checked : box27686_7_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram569_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram570_run (by decide +kernel)

private def box27686_7_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram569_right.bind (run row27686Orientation.signs 32 0x98b69675763286717621631096b86387618760878675617560727632632063a861a560729541a69096b8a9749783984086407653607287a184a1a08140815471537164519031849064a561a5a685a9839183857381738073a653765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_7_gram571_run0 : Option (Grid 12) := box27686_7_gram571_run0Rows.map Grid.ofRows
private theorem box27686_7_gram571_run0_eq : (box27686_7_gram569_right.bind (run row27686Orientation.signs 32 0x98b69675763286717621631096b86387618760878675617560727632632063a861a560729541a69096b8a9749783984086407653607287a184a1a08140815471537164519031849064a561a5a685a9839183857381738073a653765387a185a175a184a154a1a471a3716320)) = box27686_7_gram571_run0 := by decide +kernel

private def box27686_7_gram571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram571_run0.bind (run row27686Orientation.signs 22 0x98b69675763286717621631096b86387618760878675617560727632632063a861a560729541a69096b8a974))).map Grid.toRows)
private def box27686_7_gram571_run32 : Option (Grid 12) := box27686_7_gram571_run32Rows.map Grid.ofRows
private theorem box27686_7_gram571_run32_eq : (box27686_7_gram571_run0.bind (run row27686Orientation.signs 22 0x98b69675763286717621631096b86387618760878675617560727632632063a861a560729541a69096b8a974)) = box27686_7_gram571_run32 := by decide +kernel

private theorem box27686_7_gram571_run : box27686_7_gram569_right.bind (run row27686Orientation.signs 54 0x98b69675763286717621631096b86387618760878675617560727632632063a861a560729541a69096b8a9749783984086407653607287a184a1a08140815471537164519031849064a561a5a685a9839183857381738073a653765387a185a175a184a154a1a471a3716320) = box27686_7_gram571_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b69675763286717621631096b86387618760878675617560727632632063a861a560729541a69096b8a9749783984086407653607287a184a1a08140815471537164519031849064a561a5a685a9839183857381738073a653765387a185a175a184a154a1a471a3716320 box27686_7_gram571_run0_eq (box27686_7_gram571_run32_eq)

def box27686_7_gram571 : Tree 12 := .close 54 0x98b69675763286717621631096b86387618760878675617560727632632063a861a560729541a69096b8a9749783984086407653607287a184a1a08140815471537164519031849064a561a5a685a9839183857381738073a653765387a185a175a184a154a1a471a3716320
private theorem box27686_7_gram571_checked : box27686_7_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram569_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram571_run (by decide +kernel)

def box27686_7_gram569 : Tree 12 := .split 19 0x607276536320b08321734081857153713270b3a8a073607275a184a1a471a371765197317031 1 10 (52597472599888) box27686_7_gram570 box27686_7_gram571
private theorem box27686_7_gram569_checked : box27686_7_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram567_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram569_run box27686_7_gram569_left_eq box27686_7_gram569_right_eq box27686_7_gram570_checked box27686_7_gram571_checked

def box27686_7_gram567 : Tree 12 := .split 25 0x4081847343904081847398314390b78391838173807387a1708140818490983084738173807387a191809830817380737031 1 7 (-29110064266603) box27686_7_gram568 box27686_7_gram569
private theorem box27686_7_gram567_checked : box27686_7_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram561_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram567_run box27686_7_gram567_left_eq box27686_7_gram567_right_eq box27686_7_gram568_checked box27686_7_gram569_checked

def box27686_7_gram561 : Tree 12 := .split 0 0x0 3 7 (96699644592924) box27686_7_gram562 box27686_7_gram567
private theorem box27686_7_gram561_checked : box27686_7_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram555_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram561_run box27686_7_gram561_left_eq box27686_7_gram561_right_eq box27686_7_gram562_checked box27686_7_gram567_checked

def box27686_7_gram555 : Tree 12 := .split 6 0x923032707081807370818073 1 10 (40853768433245) box27686_7_gram556 box27686_7_gram561
private theorem box27686_7_gram555_checked : box27686_7_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram553_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram555_run box27686_7_gram555_left_eq box27686_7_gram555_right_eq box27686_7_gram556_checked box27686_7_gram561_checked

def box27686_7_gram553 : Tree 12 := .split 2 0x84934371 1 7 (-40853768433246) box27686_7_gram554 box27686_7_gram555
theorem box27686_7_gram553_checked : box27686_7_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram535_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram553_run box27686_7_gram553_left_eq box27686_7_gram553_right_eq box27686_7_gram554_checked box27686_7_gram555_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram786_right.bind (run row27686Orientation.signs 10 0x9230213032102130321021308471327187317031))).map Grid.toRows)
private def box27686_2_gram814_run0 : Option (Grid 12) := box27686_2_gram814_run0Rows.map Grid.ofRows
private theorem box27686_2_gram814_run0_eq : (box27686_2_gram786_right.bind (run row27686Orientation.signs 10 0x9230213032102130321021308471327187317031)) = box27686_2_gram814_run0 := by decide +kernel

private theorem box27686_2_gram814_run : box27686_2_gram786_right.bind (run row27686Orientation.signs 10 0x9230213032102130321021308471327187317031) = box27686_2_gram814_run0 :=
  box27686_2_gram814_run0_eq

private def box27686_2_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram814_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram814_left : Option (Grid 12) := box27686_2_gram814_leftRows.map Grid.ofRows
private theorem box27686_2_gram814_left_eq : splitChild? row27686Orientation.signs box27686_2_gram814_run0 0 0 1 10 (85803722768117) false = box27686_2_gram814_left := by decide +kernel

private def box27686_2_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram814_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram814_right : Option (Grid 12) := box27686_2_gram814_rightRows.map Grid.ofRows
private theorem box27686_2_gram814_right_eq : splitChild? row27686Orientation.signs box27686_2_gram814_run0 0 0 1 10 (85803722768117) true = box27686_2_gram814_right := by decide +kernel

private def box27686_2_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram814_left.bind (run row27686Orientation.signs 32 0x907397b270b2b792b072b781b28182719731703192a0a9809780b1802180b09882a7b197a087b78391837183b08381739043a07287a1b7817381a0817081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1))).map Grid.toRows)
private def box27686_2_gram815_run0 : Option (Grid 12) := box27686_2_gram815_run0Rows.map Grid.ofRows
private theorem box27686_2_gram815_run0_eq : (box27686_2_gram814_left.bind (run row27686Orientation.signs 32 0x907397b270b2b792b072b781b28182719731703192a0a9809780b1802180b09882a7b197a087b78391837183b08381739043a07287a1b7817381a0817081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1)) = box27686_2_gram815_run0 := by decide +kernel

private def box27686_2_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram815_run0.bind (run row27686Orientation.signs 20 0x907397b270b2b792b072b781b28182719731703192a0a9809780b1802180b09882a7b197a087b783))).map Grid.toRows)
private def box27686_2_gram815_run32 : Option (Grid 12) := box27686_2_gram815_run32Rows.map Grid.ofRows
private theorem box27686_2_gram815_run32_eq : (box27686_2_gram815_run0.bind (run row27686Orientation.signs 20 0x907397b270b2b792b072b781b28182719731703192a0a9809780b1802180b09882a7b197a087b783)) = box27686_2_gram815_run32 := by decide +kernel

private theorem box27686_2_gram815_run : box27686_2_gram814_left.bind (run row27686Orientation.signs 52 0x907397b270b2b792b072b781b28182719731703192a0a9809780b1802180b09882a7b197a087b78391837183b08381739043a07287a1b7817381a0817081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1) = box27686_2_gram815_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x907397b270b2b792b072b781b28182719731703192a0a9809780b1802180b09882a7b197a087b78391837183b08381739043a07287a1b7817381a0817081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1 box27686_2_gram815_run0_eq (box27686_2_gram815_run32_eq)

def box27686_2_gram815 : Tree 12 := .close 52 0x907397b270b2b792b072b781b28182719731703192a0a9809780b1802180b09882a7b197a087b78391837183b08381739043a07287a1b7817381a0817081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1
private theorem box27686_2_gram815_checked : box27686_2_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram814_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram815_run (by decide +kernel)

private def box27686_2_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram814_right.bind (run row27686Orientation.signs 4 0x7083a27387a1a371))).map Grid.toRows)
private def box27686_2_gram816_run0 : Option (Grid 12) := box27686_2_gram816_run0Rows.map Grid.ofRows
private theorem box27686_2_gram816_run0_eq : (box27686_2_gram814_right.bind (run row27686Orientation.signs 4 0x7083a27387a1a371)) = box27686_2_gram816_run0 := by decide +kernel

private theorem box27686_2_gram816_run : box27686_2_gram814_right.bind (run row27686Orientation.signs 4 0x7083a27387a1a371) = box27686_2_gram816_run0 :=
  box27686_2_gram816_run0_eq

private def box27686_2_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram816_run0 0 0 1 7 (-33610235685000) false).map Grid.toRows)
private def box27686_2_gram816_left : Option (Grid 12) := box27686_2_gram816_leftRows.map Grid.ofRows
private theorem box27686_2_gram816_left_eq : splitChild? row27686Orientation.signs box27686_2_gram816_run0 0 0 1 7 (-33610235685000) false = box27686_2_gram816_left := by decide +kernel

private def box27686_2_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram816_run0 0 0 1 7 (-33610235685000) true).map Grid.toRows)
private def box27686_2_gram816_right : Option (Grid 12) := box27686_2_gram816_rightRows.map Grid.ofRows
private theorem box27686_2_gram816_right_eq : splitChild? row27686Orientation.signs box27686_2_gram816_run0 0 0 1 7 (-33610235685000) true = box27686_2_gram816_right := by decide +kernel

private def box27686_2_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram816_left.bind (run row27686Orientation.signs 18 0x2165618252a1a27182712180827082a781a7a1877183708382738173807387a187317031))).map Grid.toRows)
private def box27686_2_gram817_run0 : Option (Grid 12) := box27686_2_gram817_run0Rows.map Grid.ofRows
private theorem box27686_2_gram817_run0_eq : (box27686_2_gram816_left.bind (run row27686Orientation.signs 18 0x2165618252a1a27182712180827082a781a7a1877183708382738173807387a187317031)) = box27686_2_gram817_run0 := by decide +kernel

private theorem box27686_2_gram817_run : box27686_2_gram816_left.bind (run row27686Orientation.signs 18 0x2165618252a1a27182712180827082a781a7a1877183708382738173807387a187317031) = box27686_2_gram817_run0 :=
  box27686_2_gram817_run0_eq

def box27686_2_gram817 : Tree 12 := .close 18 0x2165618252a1a27182712180827082a781a7a1877183708382738173807387a187317031
private theorem box27686_2_gram817_checked : box27686_2_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram816_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram817_run (by decide +kernel)

private def box27686_2_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram816_right.bind (run row27686Orientation.signs 32 0x21868675617582a38673a372a2717621a3216321213063206120321032a721a776a28571a271a621a321602121306120321021a760727081a2712130321082a732a721a78173807375a1a371a2717031))).map Grid.toRows)
private def box27686_2_gram818_run0 : Option (Grid 12) := box27686_2_gram818_run0Rows.map Grid.ofRows
private theorem box27686_2_gram818_run0_eq : (box27686_2_gram816_right.bind (run row27686Orientation.signs 32 0x21868675617582a38673a372a2717621a3216321213063206120321032a721a776a28571a271a621a321602121306120321021a760727081a2712130321082a732a721a78173807375a1a371a2717031)) = box27686_2_gram818_run0 := by decide +kernel

private def box27686_2_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram818_run0.bind (run row27686Orientation.signs 8 0x21868675617582a38673a372a2717621))).map Grid.toRows)
private def box27686_2_gram818_run32 : Option (Grid 12) := box27686_2_gram818_run32Rows.map Grid.ofRows
private theorem box27686_2_gram818_run32_eq : (box27686_2_gram818_run0.bind (run row27686Orientation.signs 8 0x21868675617582a38673a372a2717621)) = box27686_2_gram818_run32 := by decide +kernel

private theorem box27686_2_gram818_run : box27686_2_gram816_right.bind (run row27686Orientation.signs 40 0x21868675617582a38673a372a2717621a3216321213063206120321032a721a776a28571a271a621a321602121306120321021a760727081a2712130321082a732a721a78173807375a1a371a2717031) = box27686_2_gram818_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x21868675617582a38673a372a2717621a3216321213063206120321032a721a776a28571a271a621a321602121306120321021a760727081a2712130321082a732a721a78173807375a1a371a2717031 box27686_2_gram818_run0_eq (box27686_2_gram818_run32_eq)

def box27686_2_gram818 : Tree 12 := .close 40 0x21868675617582a38673a372a2717621a3216321213063206120321032a721a776a28571a271a621a321602121306120321021a760727081a2712130321082a732a721a78173807375a1a371a2717031
private theorem box27686_2_gram818_checked : box27686_2_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram816_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram818_run (by decide +kernel)

def box27686_2_gram816 : Tree 12 := .split 4 0x7083a27387a1a371 1 7 (-33610235685000) box27686_2_gram817 box27686_2_gram818
private theorem box27686_2_gram816_checked : box27686_2_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram814_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram816_run box27686_2_gram816_left_eq box27686_2_gram816_right_eq box27686_2_gram817_checked box27686_2_gram818_checked

def box27686_2_gram814 : Tree 12 := .split 10 0x9230213032102130321021308471327187317031 1 10 (85803722768117) box27686_2_gram815 box27686_2_gram816
theorem box27686_2_gram814_checked : box27686_2_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram786_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram814_run box27686_2_gram814_left_eq box27686_2_gram814_right_eq box27686_2_gram815_checked box27686_2_gram816_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

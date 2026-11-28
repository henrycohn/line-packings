module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.Bounds

/-! # Gram checks for row 27688 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram16_right.bind (run row27688Orientation.signs 4 0xa387508480737031))).map Grid.toRows)
private def box27688_12_gram60_run0 : Option (Grid 12) := box27688_12_gram60_run0Rows.map Grid.ofRows
private theorem box27688_12_gram60_run0_eq : (box27688_12_gram16_right.bind (run row27688Orientation.signs 4 0xa387508480737031)) = box27688_12_gram60_run0 := by decide +kernel

private theorem box27688_12_gram60_run : box27688_12_gram16_right.bind (run row27688Orientation.signs 4 0xa387508480737031) = box27688_12_gram60_run0 :=
  box27688_12_gram60_run0_eq

private def box27688_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram60_run0 0 0 1 7 (-92997719735622) false).map Grid.toRows)
private def box27688_12_gram60_left : Option (Grid 12) := box27688_12_gram60_leftRows.map Grid.ofRows
private theorem box27688_12_gram60_left_eq : splitChild? row27688Orientation.signs box27688_12_gram60_run0 0 0 1 7 (-92997719735622) false = box27688_12_gram60_left := by decide +kernel

private def box27688_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram60_run0 0 0 1 7 (-92997719735622) true).map Grid.toRows)
private def box27688_12_gram60_right : Option (Grid 12) := box27688_12_gram60_rightRows.map Grid.ofRows
private theorem box27688_12_gram60_right_eq : splitChild? row27688Orientation.signs box27688_12_gram60_run0 0 0 1 7 (-92997719735622) true = box27688_12_gram60_right := by decide +kernel

private def box27688_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram60_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531))).map Grid.toRows)
private def box27688_12_gram61_run0 : Option (Grid 12) := box27688_12_gram61_run0Rows.map Grid.ofRows
private theorem box27688_12_gram61_run0_eq : (box27688_12_gram60_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531)) = box27688_12_gram61_run0 := by decide +kernel

private theorem box27688_12_gram61_run : box27688_12_gram60_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531) = box27688_12_gram61_run0 :=
  box27688_12_gram61_run0_eq

def box27688_12_gram61 : Tree 12 := .close 9 0x73a575a375212130321052a3217332717531
private theorem box27688_12_gram61_checked : box27688_12_gram61.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram61_run (by decide +kernel)

private def box27688_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram60_right.bind (run row27688Orientation.signs 17 0x738575a385735371a387738575a385735371738575a3b5a7a3875387738575a37541))).map Grid.toRows)
private def box27688_12_gram62_run0 : Option (Grid 12) := box27688_12_gram62_run0Rows.map Grid.ofRows
private theorem box27688_12_gram62_run0_eq : (box27688_12_gram60_right.bind (run row27688Orientation.signs 17 0x738575a385735371a387738575a385735371738575a3b5a7a3875387738575a37541)) = box27688_12_gram62_run0 := by decide +kernel

private theorem box27688_12_gram62_run : box27688_12_gram60_right.bind (run row27688Orientation.signs 17 0x738575a385735371a387738575a385735371738575a3b5a7a3875387738575a37541) = box27688_12_gram62_run0 :=
  box27688_12_gram62_run0_eq

private def box27688_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram62_run0 0 0 1 7 (-81929460027095) false).map Grid.toRows)
private def box27688_12_gram62_left : Option (Grid 12) := box27688_12_gram62_leftRows.map Grid.ofRows
private theorem box27688_12_gram62_left_eq : splitChild? row27688Orientation.signs box27688_12_gram62_run0 0 0 1 7 (-81929460027095) false = box27688_12_gram62_left := by decide +kernel

private def box27688_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram62_run0 0 0 1 7 (-81929460027095) true).map Grid.toRows)
private def box27688_12_gram62_right : Option (Grid 12) := box27688_12_gram62_rightRows.map Grid.ofRows
private theorem box27688_12_gram62_right_eq : splitChild? row27688Orientation.signs box27688_12_gram62_run0 0 0 1 7 (-81929460027095) true = box27688_12_gram62_right := by decide +kernel

private def box27688_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram62_left.bind (run row27688Orientation.signs 14 0x52b6b5a3b27352733270b3a7a387b3a5327173517051753170315031))).map Grid.toRows)
private def box27688_12_gram63_run0 : Option (Grid 12) := box27688_12_gram63_run0Rows.map Grid.ofRows
private theorem box27688_12_gram63_run0_eq : (box27688_12_gram62_left.bind (run row27688Orientation.signs 14 0x52b6b5a3b27352733270b3a7a387b3a5327173517051753170315031)) = box27688_12_gram63_run0 := by decide +kernel

private theorem box27688_12_gram63_run : box27688_12_gram62_left.bind (run row27688Orientation.signs 14 0x52b6b5a3b27352733270b3a7a387b3a5327173517051753170315031) = box27688_12_gram63_run0 :=
  box27688_12_gram63_run0_eq

def box27688_12_gram63 : Tree 12 := .close 14 0x52b6b5a3b27352733270b3a7a387b3a5327173517051753170315031
private theorem box27688_12_gram63_checked : box27688_12_gram63.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram63_run (by decide +kernel)

private def box27688_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram62_right.bind (run row27688Orientation.signs 22 0x715275323251215052b6b5a375a3b2735273537150313270b3a7a387b3a5738575a385735371705170315031))).map Grid.toRows)
private def box27688_12_gram64_run0 : Option (Grid 12) := box27688_12_gram64_run0Rows.map Grid.ofRows
private theorem box27688_12_gram64_run0_eq : (box27688_12_gram62_right.bind (run row27688Orientation.signs 22 0x715275323251215052b6b5a375a3b2735273537150313270b3a7a387b3a5738575a385735371705170315031)) = box27688_12_gram64_run0 := by decide +kernel

private theorem box27688_12_gram64_run : box27688_12_gram62_right.bind (run row27688Orientation.signs 22 0x715275323251215052b6b5a375a3b2735273537150313270b3a7a387b3a5738575a385735371705170315031) = box27688_12_gram64_run0 :=
  box27688_12_gram64_run0_eq

def box27688_12_gram64 : Tree 12 := .close 22 0x715275323251215052b6b5a375a3b2735273537150313270b3a7a387b3a5738575a385735371705170315031
private theorem box27688_12_gram64_checked : box27688_12_gram64.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram64_run (by decide +kernel)

def box27688_12_gram62 : Tree 12 := .split 17 0x738575a385735371a387738575a385735371738575a3b5a7a3875387738575a37541 1 7 (-81929460027095) box27688_12_gram63 box27688_12_gram64
private theorem box27688_12_gram62_checked : box27688_12_gram62.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram62_run box27688_12_gram62_left_eq box27688_12_gram62_right_eq box27688_12_gram63_checked box27688_12_gram64_checked

def box27688_12_gram60 : Tree 12 := .split 4 0xa387508480737031 1 7 (-92997719735622) box27688_12_gram61 box27688_12_gram62
theorem box27688_12_gram60_checked : box27688_12_gram60.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram60_run box27688_12_gram60_left_eq box27688_12_gram60_right_eq box27688_12_gram61_checked box27688_12_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.Bounds

/-! # Gram checks for row 12184 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram91_right.bind (run row12184Orientation.signs 12 0xb67561306520a0526052652060526520a0756075b2656052))).map Grid.toRows)
private def box12184_14_gram111_run0 : Option (Grid 12) := box12184_14_gram111_run0Rows.map Grid.ofRows
private theorem box12184_14_gram111_run0_eq : (box12184_14_gram91_right.bind (run row12184Orientation.signs 12 0xb67561306520a0526052652060526520a0756075b2656052)) = box12184_14_gram111_run0 := by decide +kernel

private theorem box12184_14_gram111_run : box12184_14_gram91_right.bind (run row12184Orientation.signs 12 0xb67561306520a0526052652060526520a0756075b2656052) = box12184_14_gram111_run0 :=
  box12184_14_gram111_run0_eq

private def box12184_14_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram111_run0 0 0 0 7 (141341727686333) false).map Grid.toRows)
private def box12184_14_gram111_left : Option (Grid 12) := box12184_14_gram111_leftRows.map Grid.ofRows
private theorem box12184_14_gram111_left_eq : splitChild? row12184Orientation.signs box12184_14_gram111_run0 0 0 0 7 (141341727686333) false = box12184_14_gram111_left := by decide +kernel

private def box12184_14_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram111_run0 0 0 0 7 (141341727686333) true).map Grid.toRows)
private def box12184_14_gram111_right : Option (Grid 12) := box12184_14_gram111_rightRows.map Grid.ofRows
private theorem box12184_14_gram111_right_eq : splitChild? row12184Orientation.signs box12184_14_gram111_run0 0 0 0 7 (141341727686333) true = box12184_14_gram111_right := by decide +kernel

private def box12184_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram111_left.bind (run row12184Orientation.signs 32 0xb1a2a052b2a0a130a2b5b2a5a052a6b0b2a0a2b5b2a5a052b2a0a2b5b2a5a052b2a0a2b5b2a5a052b2a0a2b5a052b2a0a2b5b2a5b2a0a2b5a052b2a0a2b5b2a0b0a5a0522170a250b1766175b075a0527261637061705170a25072507130))).map Grid.toRows)
private def box12184_14_gram112_run0 : Option (Grid 12) := box12184_14_gram112_run0Rows.map Grid.ofRows
private theorem box12184_14_gram112_run0_eq : (box12184_14_gram111_left.bind (run row12184Orientation.signs 32 0xb1a2a052b2a0a130a2b5b2a5a052a6b0b2a0a2b5b2a5a052b2a0a2b5b2a5a052b2a0a2b5b2a5a052b2a0a2b5a052b2a0a2b5b2a5b2a0a2b5a052b2a0a2b5b2a0b0a5a0522170a250b1766175b075a0527261637061705170a25072507130)) = box12184_14_gram112_run0 := by decide +kernel

private def box12184_14_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram112_run0.bind (run row12184Orientation.signs 15 0xb1a2a052b2a0a130a2b5b2a5a052a6b0b2a0a2b5b2a5a052b2a0a2b5b2a5))).map Grid.toRows)
private def box12184_14_gram112_run32 : Option (Grid 12) := box12184_14_gram112_run32Rows.map Grid.ofRows
private theorem box12184_14_gram112_run32_eq : (box12184_14_gram112_run0.bind (run row12184Orientation.signs 15 0xb1a2a052b2a0a130a2b5b2a5a052a6b0b2a0a2b5b2a5a052b2a0a2b5b2a5)) = box12184_14_gram112_run32 := by decide +kernel

private theorem box12184_14_gram112_run : box12184_14_gram111_left.bind (run row12184Orientation.signs 47 0xb1a2a052b2a0a130a2b5b2a5a052a6b0b2a0a2b5b2a5a052b2a0a2b5b2a5a052b2a0a2b5b2a5a052b2a0a2b5a052b2a0a2b5b2a5b2a0a2b5a052b2a0a2b5b2a0b0a5a0522170a250b1766175b075a0527261637061705170a25072507130) = box12184_14_gram112_run32 :=
  run_from_eq row12184Orientation.signs 32 15 0xb1a2a052b2a0a130a2b5b2a5a052a6b0b2a0a2b5b2a5a052b2a0a2b5b2a5a052b2a0a2b5b2a5a052b2a0a2b5a052b2a0a2b5b2a5b2a0a2b5a052b2a0a2b5b2a0b0a5a0522170a250b1766175b075a0527261637061705170a25072507130 box12184_14_gram112_run0_eq (box12184_14_gram112_run32_eq)

private def box12184_14_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram112_run32 0 0 0 5 (198044980524768) false).map Grid.toRows)
private def box12184_14_gram112_left : Option (Grid 12) := box12184_14_gram112_leftRows.map Grid.ofRows
private theorem box12184_14_gram112_left_eq : splitChild? row12184Orientation.signs box12184_14_gram112_run32 0 0 0 5 (198044980524768) false = box12184_14_gram112_left := by decide +kernel

private def box12184_14_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram112_run32 0 0 0 5 (198044980524768) true).map Grid.toRows)
private def box12184_14_gram112_right : Option (Grid 12) := box12184_14_gram112_rightRows.map Grid.ofRows
private theorem box12184_14_gram112_right_eq : splitChild? row12184Orientation.signs box12184_14_gram112_run32 0 0 0 5 (198044980524768) true = box12184_14_gram112_right := by decide +kernel

private def box12184_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram112_left.bind (run row12184Orientation.signs 28 0x9062a0526052652086b9b6a792b65176a2b5b2a5b0a5a675b2a06170b1a2a0526052a250a1306520b6a7a675b075a075a0526052a2506520))).map Grid.toRows)
private def box12184_14_gram113_run0 : Option (Grid 12) := box12184_14_gram113_run0Rows.map Grid.ofRows
private theorem box12184_14_gram113_run0_eq : (box12184_14_gram112_left.bind (run row12184Orientation.signs 28 0x9062a0526052652086b9b6a792b65176a2b5b2a5b0a5a675b2a06170b1a2a0526052a250a1306520b6a7a675b075a075a0526052a2506520)) = box12184_14_gram113_run0 := by decide +kernel

private theorem box12184_14_gram113_run : box12184_14_gram112_left.bind (run row12184Orientation.signs 28 0x9062a0526052652086b9b6a792b65176a2b5b2a5b0a5a675b2a06170b1a2a0526052a250a1306520b6a7a675b075a075a0526052a2506520) = box12184_14_gram113_run0 :=
  box12184_14_gram113_run0_eq

private def box12184_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram113_run0 0 0 0 7 (131182598986461) false).map Grid.toRows)
private def box12184_14_gram113_left : Option (Grid 12) := box12184_14_gram113_leftRows.map Grid.ofRows
private theorem box12184_14_gram113_left_eq : splitChild? row12184Orientation.signs box12184_14_gram113_run0 0 0 0 7 (131182598986461) false = box12184_14_gram113_left := by decide +kernel

private def box12184_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram113_run0 0 0 0 7 (131182598986461) true).map Grid.toRows)
private def box12184_14_gram113_right : Option (Grid 12) := box12184_14_gram113_rightRows.map Grid.ofRows
private theorem box12184_14_gram113_right_eq : splitChild? row12184Orientation.signs box12184_14_gram113_run0 0 0 0 7 (131182598986461) true = box12184_14_gram113_right := by decide +kernel

private def box12184_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram113_left.bind (run row12184Orientation.signs 28 0xb19691a4a9b0b98090b690b19041b980a1b791b690b691a461a464b140a191b0b980b170a1b790b640b6b986b175b07586b0617051707130))).map Grid.toRows)
private def box12184_14_gram114_run0 : Option (Grid 12) := box12184_14_gram114_run0Rows.map Grid.ofRows
private theorem box12184_14_gram114_run0_eq : (box12184_14_gram113_left.bind (run row12184Orientation.signs 28 0xb19691a4a9b0b98090b690b19041b980a1b791b690b691a461a464b140a191b0b980b170a1b790b640b6b986b175b07586b0617051707130)) = box12184_14_gram114_run0 := by decide +kernel

private theorem box12184_14_gram114_run : box12184_14_gram113_left.bind (run row12184Orientation.signs 28 0xb19691a4a9b0b98090b690b19041b980a1b791b690b691a461a464b140a191b0b980b170a1b790b640b6b986b175b07586b0617051707130) = box12184_14_gram114_run0 :=
  box12184_14_gram114_run0_eq

def box12184_14_gram114 : Tree 12 := .close 28 0xb19691a4a9b0b98090b690b19041b980a1b791b690b691a461a464b140a191b0b980b170a1b790b640b6b986b175b07586b0617051707130
private theorem box12184_14_gram114_checked : box12184_14_gram114.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram113_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram114_run (by decide +kernel)

private def box12184_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram113_right.bind (run row12184Orientation.signs 32 0xa1949164916264b1a9b0b4a092a0b1a021a0b980b170a940a1406130a1b790b640b6a2b5b2a5b0a56375b075a07561a4a964b16450a2a052605264b140b1b4a0b2a0b9806370b1706170a250a13065205310a1b7b9a7b6a790b640b697a6b0a5a675b175b075a075607561b49062605264b140b140316570b170617051707130))).map Grid.toRows)
private def box12184_14_gram115_run0 : Option (Grid 12) := box12184_14_gram115_run0Rows.map Grid.ofRows
private theorem box12184_14_gram115_run0_eq : (box12184_14_gram113_right.bind (run row12184Orientation.signs 32 0xa1949164916264b1a9b0b4a092a0b1a021a0b980b170a940a1406130a1b790b640b6a2b5b2a5b0a56375b075a07561a4a964b16450a2a052605264b140b1b4a0b2a0b9806370b1706170a250a13065205310a1b7b9a7b6a790b640b697a6b0a5a675b175b075a075607561b49062605264b140b140316570b170617051707130)) = box12184_14_gram115_run0 := by decide +kernel

private def box12184_14_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram115_run0.bind (run row12184Orientation.signs 32 0xa1949164916264b1a9b0b4a092a0b1a021a0b980b170a940a1406130a1b790b640b6a2b5b2a5b0a56375b075a07561a4a964b16450a2a052605264b140b1b4a0))).map Grid.toRows)
private def box12184_14_gram115_run32 : Option (Grid 12) := box12184_14_gram115_run32Rows.map Grid.ofRows
private theorem box12184_14_gram115_run32_eq : (box12184_14_gram115_run0.bind (run row12184Orientation.signs 32 0xa1949164916264b1a9b0b4a092a0b1a021a0b980b170a940a1406130a1b790b640b6a2b5b2a5b0a56375b075a07561a4a964b16450a2a052605264b140b1b4a0)) = box12184_14_gram115_run32 := by decide +kernel

private theorem box12184_14_gram115_run : box12184_14_gram113_right.bind (run row12184Orientation.signs 64 0xa1949164916264b1a9b0b4a092a0b1a021a0b980b170a940a1406130a1b790b640b6a2b5b2a5b0a56375b075a07561a4a964b16450a2a052605264b140b1b4a0b2a0b9806370b1706170a250a13065205310a1b7b9a7b6a790b640b697a6b0a5a675b175b075a075607561b49062605264b140b140316570b170617051707130) = box12184_14_gram115_run32 :=
  run_from_eq row12184Orientation.signs 32 32 0xa1949164916264b1a9b0b4a092a0b1a021a0b980b170a940a1406130a1b790b640b6a2b5b2a5b0a56375b075a07561a4a964b16450a2a052605264b140b1b4a0b2a0b9806370b1706170a250a13065205310a1b7b9a7b6a790b640b697a6b0a5a675b175b075a075607561b49062605264b140b140316570b170617051707130 box12184_14_gram115_run0_eq (box12184_14_gram115_run32_eq)

def box12184_14_gram115 : Tree 12 := .close 64 0xa1949164916264b1a9b0b4a092a0b1a021a0b980b170a940a1406130a1b790b640b6a2b5b2a5b0a56375b075a07561a4a964b16450a2a052605264b140b1b4a0b2a0b9806370b1706170a250a13065205310a1b7b9a7b6a790b640b697a6b0a5a675b175b075a075607561b49062605264b140b140316570b170617051707130
private theorem box12184_14_gram115_checked : box12184_14_gram115.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram113_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram115_run (by decide +kernel)

def box12184_14_gram113 : Tree 12 := .split 28 0x9062a0526052652086b9b6a792b65176a2b5b2a5b0a5a675b2a06170b1a2a0526052a250a1306520b6a7a675b075a075a0526052a2506520 0 7 (131182598986461) box12184_14_gram114 box12184_14_gram115
private theorem box12184_14_gram113_checked : box12184_14_gram113.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram112_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram113_run box12184_14_gram113_left_eq box12184_14_gram113_right_eq box12184_14_gram114_checked box12184_14_gram115_checked

private def box12184_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram112_right.bind (run row12184Orientation.signs 32 0x304143a0a3b740b6b0a5b375a0755062a052605264b140b140a1b1a05360a250a130613065205310b6a7b0a5a6756375b175a0756075b3a2a0526052657032705170a25072505310))).map Grid.toRows)
private def box12184_14_gram116_run0 : Option (Grid 12) := box12184_14_gram116_run0Rows.map Grid.ofRows
private theorem box12184_14_gram116_run0_eq : (box12184_14_gram112_right.bind (run row12184Orientation.signs 32 0x304143a0a3b740b6b0a5b375a0755062a052605264b140b140a1b1a05360a250a130613065205310b6a7b0a5a6756375b175a0756075b3a2a0526052657032705170a25072505310)) = box12184_14_gram116_run0 := by decide +kernel

private def box12184_14_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram116_run0.bind (run row12184Orientation.signs 4 0x304143a0a3b740b6))).map Grid.toRows)
private def box12184_14_gram116_run32 : Option (Grid 12) := box12184_14_gram116_run32Rows.map Grid.ofRows
private theorem box12184_14_gram116_run32_eq : (box12184_14_gram116_run0.bind (run row12184Orientation.signs 4 0x304143a0a3b740b6)) = box12184_14_gram116_run32 := by decide +kernel

private theorem box12184_14_gram116_run : box12184_14_gram112_right.bind (run row12184Orientation.signs 36 0x304143a0a3b740b6b0a5b375a0755062a052605264b140b140a1b1a05360a250a130613065205310b6a7b0a5a6756375b175a0756075b3a2a0526052657032705170a25072505310) = box12184_14_gram116_run32 :=
  run_from_eq row12184Orientation.signs 32 4 0x304143a0a3b740b6b0a5b375a0755062a052605264b140b140a1b1a05360a250a130613065205310b6a7b0a5a6756375b175a0756075b3a2a0526052657032705170a25072505310 box12184_14_gram116_run0_eq (box12184_14_gram116_run32_eq)

def box12184_14_gram116 : Tree 12 := .close 36 0x304143a0a3b740b6b0a5b375a0755062a052605264b140b140a1b1a05360a250a130613065205310b6a7b0a5a6756375b175a0756075b3a2a0526052657032705170a25072505310
private theorem box12184_14_gram116_checked : box12184_14_gram116.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram112_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram116_run (by decide +kernel)

def box12184_14_gram112 : Tree 12 := .split 47 0xb1a2a052b2a0a130a2b5b2a5a052a6b0b2a0a2b5b2a5a052b2a0a2b5b2a5a052b2a0a2b5b2a5a052b2a0a2b5a052b2a0a2b5b2a5b2a0a2b5a052b2a0a2b5b2a0b0a5a0522170a250b1766175b075a0527261637061705170a25072507130 0 5 (198044980524768) box12184_14_gram113 box12184_14_gram116
private theorem box12184_14_gram112_checked : box12184_14_gram112.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram111_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram112_run box12184_14_gram112_left_eq box12184_14_gram112_right_eq box12184_14_gram113_checked box12184_14_gram116_checked

private def box12184_14_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram111_right.bind (run row12184Orientation.signs 3 0x607560526570))).map Grid.toRows)
private def box12184_14_gram117_run0 : Option (Grid 12) := box12184_14_gram117_run0Rows.map Grid.ofRows
private theorem box12184_14_gram117_run0_eq : (box12184_14_gram111_right.bind (run row12184Orientation.signs 3 0x607560526570)) = box12184_14_gram117_run0 := by decide +kernel

private theorem box12184_14_gram117_run : box12184_14_gram111_right.bind (run row12184Orientation.signs 3 0x607560526570) = box12184_14_gram117_run0 :=
  box12184_14_gram117_run0_eq

def box12184_14_gram117 : Tree 12 := .close 3 0x607560526570
private theorem box12184_14_gram117_checked : box12184_14_gram117.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram111_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram117_run (by decide +kernel)

def box12184_14_gram111 : Tree 12 := .split 12 0xb67561306520a0526052652060526520a0756075b2656052 0 7 (141341727686333) box12184_14_gram112 box12184_14_gram117
theorem box12184_14_gram111_checked : box12184_14_gram111.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram91_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram111_run box12184_14_gram111_left_eq box12184_14_gram111_right_eq box12184_14_gram112_checked box12184_14_gram117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

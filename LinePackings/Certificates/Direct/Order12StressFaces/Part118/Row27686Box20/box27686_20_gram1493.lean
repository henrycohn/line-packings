module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1492_left.bind (run row27686Orientation.signs 6 0x5431507375a1437175317031))).map Grid.toRows)
private def box27686_20_gram1493_run0 : Option (Grid 12) := box27686_20_gram1493_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1493_run0_eq : (box27686_20_gram1492_left.bind (run row27686Orientation.signs 6 0x5431507375a1437175317031)) = box27686_20_gram1493_run0 := by decide +kernel

private theorem box27686_20_gram1493_run : box27686_20_gram1492_left.bind (run row27686Orientation.signs 6 0x5431507375a1437175317031) = box27686_20_gram1493_run0 :=
  box27686_20_gram1493_run0_eq

private def box27686_20_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1493_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram1493_left : Option (Grid 12) := box27686_20_gram1493_leftRows.map Grid.ofRows
private theorem box27686_20_gram1493_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1493_run0 0 0 1 10 (138943994674910) false = box27686_20_gram1493_left := by decide +kernel

private def box27686_20_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1493_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram1493_right : Option (Grid 12) := box27686_20_gram1493_rightRows.map Grid.ofRows
private theorem box27686_20_gram1493_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1493_run0 0 0 1 10 (138943994674910) true = box27686_20_gram1493_right := by decide +kernel

private def box27686_20_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1493_left.bind (run row27686Orientation.signs 30 0x807387a0807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0a073807384a787a3a3414031a3755371435175a154a1a471a051))).map Grid.toRows)
private def box27686_20_gram1494_run0 : Option (Grid 12) := box27686_20_gram1494_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1494_run0_eq : (box27686_20_gram1493_left.bind (run row27686Orientation.signs 30 0x807387a0807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0a073807384a787a3a3414031a3755371435175a154a1a471a051)) = box27686_20_gram1494_run0 := by decide +kernel

private theorem box27686_20_gram1494_run : box27686_20_gram1493_left.bind (run row27686Orientation.signs 30 0x807387a0807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0a073807384a787a3a3414031a3755371435175a154a1a471a051) = box27686_20_gram1494_run0 :=
  box27686_20_gram1494_run0_eq

private def box27686_20_gram1494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1494_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram1494_left : Option (Grid 12) := box27686_20_gram1494_leftRows.map Grid.ofRows
private theorem box27686_20_gram1494_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1494_run0 0 0 3 7 (76987106416912) false = box27686_20_gram1494_left := by decide +kernel

private def box27686_20_gram1494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1494_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram1494_right : Option (Grid 12) := box27686_20_gram1494_rightRows.map Grid.ofRows
private theorem box27686_20_gram1494_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1494_run0 0 0 3 7 (76987106416912) true = box27686_20_gram1494_right := by decide +kernel

private def box27686_20_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1494_left.bind (run row27686Orientation.signs 32 0x87a1874184a08490984090a880a47194a084819397839173807387a084a0a4908490a980a940a084917497838073874187a0a4908490a980a94098408073703187a084909840))).map Grid.toRows)
private def box27686_20_gram1495_run0 : Option (Grid 12) := box27686_20_gram1495_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1495_run0_eq : (box27686_20_gram1494_left.bind (run row27686Orientation.signs 32 0x87a1874184a08490984090a880a47194a084819397839173807387a084a0a4908490a980a940a084917497838073874187a0a4908490a980a94098408073703187a084909840)) = box27686_20_gram1495_run0 := by decide +kernel

private def box27686_20_gram1495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1495_run0.bind (run row27686Orientation.signs 3 0x87a1874184a0))).map Grid.toRows)
private def box27686_20_gram1495_run32 : Option (Grid 12) := box27686_20_gram1495_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1495_run32_eq : (box27686_20_gram1495_run0.bind (run row27686Orientation.signs 3 0x87a1874184a0)) = box27686_20_gram1495_run32 := by decide +kernel

private theorem box27686_20_gram1495_run : box27686_20_gram1494_left.bind (run row27686Orientation.signs 35 0x87a1874184a08490984090a880a47194a084819397839173807387a084a0a4908490a980a940a084917497838073874187a0a4908490a980a94098408073703187a084909840) = box27686_20_gram1495_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x87a1874184a08490984090a880a47194a084819397839173807387a084a0a4908490a980a940a084917497838073874187a0a4908490a980a94098408073703187a084909840 box27686_20_gram1495_run0_eq (box27686_20_gram1495_run32_eq)

def box27686_20_gram1495 : Tree 12 := .close 35 0x87a1874184a08490984090a880a47194a084819397839173807387a084a0a4908490a980a940a084917497838073874187a0a4908490a980a94098408073703187a084909840
private theorem box27686_20_gram1495_checked : box27686_20_gram1495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1494_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1495_run (by decide +kernel)

private def box27686_20_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1494_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_20_gram1496_run0 : Option (Grid 12) := box27686_20_gram1496_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1496_run0_eq : (box27686_20_gram1494_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_20_gram1496_run0 := by decide +kernel

private theorem box27686_20_gram1496_run : box27686_20_gram1494_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_20_gram1496_run0 :=
  box27686_20_gram1496_run0_eq

def box27686_20_gram1496 : Tree 12 := .close 2 0x71a57531
private theorem box27686_20_gram1496_checked : box27686_20_gram1496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1494_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1496_run (by decide +kernel)

def box27686_20_gram1494 : Tree 12 := .split 30 0x807387a0807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0a073807384a787a3a3414031a3755371435175a154a1a471a051 3 7 (76987106416912) box27686_20_gram1495 box27686_20_gram1496
private theorem box27686_20_gram1494_checked : box27686_20_gram1494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1493_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1494_run box27686_20_gram1494_left_eq box27686_20_gram1494_right_eq box27686_20_gram1495_checked box27686_20_gram1496_checked

private def box27686_20_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1493_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451))).map Grid.toRows)
private def box27686_20_gram1497_run0 : Option (Grid 12) := box27686_20_gram1497_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1497_run0_eq : (box27686_20_gram1493_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451)) = box27686_20_gram1497_run0 := by decide +kernel

private theorem box27686_20_gram1497_run : box27686_20_gram1493_right.bind (run row27686Orientation.signs 5 0x41a771a5a17575a1a451) = box27686_20_gram1497_run0 :=
  box27686_20_gram1497_run0_eq

def box27686_20_gram1497 : Tree 12 := .close 5 0x41a771a5a17575a1a451
private theorem box27686_20_gram1497_checked : box27686_20_gram1497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1493_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1497_run (by decide +kernel)

def box27686_20_gram1493 : Tree 12 := .split 6 0x5431507375a1437175317031 1 10 (138943994674910) box27686_20_gram1494 box27686_20_gram1497
theorem box27686_20_gram1493_checked : box27686_20_gram1493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1492_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1493_run box27686_20_gram1493_left_eq box27686_20_gram1493_right_eq box27686_20_gram1494_checked box27686_20_gram1497_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_6_gram774_run : box27686_6_gram773_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram773_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram773_left

private def box27686_6_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram773_left 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram774_left : Option (Grid 12) := box27686_6_gram774_leftRows.map Grid.ofRows
private theorem box27686_6_gram774_left_eq : splitChild? row27686Orientation.signs box27686_6_gram773_left 0 0 1 7 (-87423006527693) false = box27686_6_gram774_left := by decide +kernel

private def box27686_6_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram773_left 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram774_right : Option (Grid 12) := box27686_6_gram774_rightRows.map Grid.ofRows
private theorem box27686_6_gram774_right_eq : splitChild? row27686Orientation.signs box27686_6_gram773_left 0 0 1 7 (-87423006527693) true = box27686_6_gram774_right := by decide +kernel

private def box27686_6_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram774_left.bind (run row27686Orientation.signs 9 0x43514375a974507375a1a471547175317031))).map Grid.toRows)
private def box27686_6_gram775_run0 : Option (Grid 12) := box27686_6_gram775_run0Rows.map Grid.ofRows
private theorem box27686_6_gram775_run0_eq : (box27686_6_gram774_left.bind (run row27686Orientation.signs 9 0x43514375a974507375a1a471547175317031)) = box27686_6_gram775_run0 := by decide +kernel

private theorem box27686_6_gram775_run : box27686_6_gram774_left.bind (run row27686Orientation.signs 9 0x43514375a974507375a1a471547175317031) = box27686_6_gram775_run0 :=
  box27686_6_gram775_run0_eq

private def box27686_6_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram775_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram775_left : Option (Grid 12) := box27686_6_gram775_leftRows.map Grid.ofRows
private theorem box27686_6_gram775_left_eq : splitChild? row27686Orientation.signs box27686_6_gram775_run0 0 0 1 10 (134486167441727) false = box27686_6_gram775_left := by decide +kernel

private def box27686_6_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram775_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram775_right : Option (Grid 12) := box27686_6_gram775_rightRows.map Grid.ofRows
private theorem box27686_6_gram775_right_eq : splitChild? row27686Orientation.signs box27686_6_gram775_run0 0 0 1 10 (134486167441727) true = box27686_6_gram775_right := by decide +kernel

private def box27686_6_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram775_left.bind (run row27686Orientation.signs 6 0xa3414351547175a1a471a051))).map Grid.toRows)
private def box27686_6_gram776_run0 : Option (Grid 12) := box27686_6_gram776_run0Rows.map Grid.ofRows
private theorem box27686_6_gram776_run0_eq : (box27686_6_gram775_left.bind (run row27686Orientation.signs 6 0xa3414351547175a1a471a051)) = box27686_6_gram776_run0 := by decide +kernel

private theorem box27686_6_gram776_run : box27686_6_gram775_left.bind (run row27686Orientation.signs 6 0xa3414351547175a1a471a051) = box27686_6_gram776_run0 :=
  box27686_6_gram776_run0_eq

private def box27686_6_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram776_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram776_left : Option (Grid 12) := box27686_6_gram776_leftRows.map Grid.ofRows
private theorem box27686_6_gram776_left_eq : splitChild? row27686Orientation.signs box27686_6_gram776_run0 0 0 3 7 (72239506832321) false = box27686_6_gram776_left := by decide +kernel

private def box27686_6_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram776_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram776_right : Option (Grid 12) := box27686_6_gram776_rightRows.map Grid.ofRows
private theorem box27686_6_gram776_right_eq : splitChild? row27686Orientation.signs box27686_6_gram776_run0 0 0 3 7 (72239506832321) true = box27686_6_gram776_right := by decide +kernel

private def box27686_6_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram776_left.bind (run row27686Orientation.signs 32 0xa983a341a480a94080a990a8a398a084a9838073a34198a087a084a0a4908490a940984080a4a0848493a983807398a087a084a0984084a58493a9838573807387a0a9408073a3415431403187a09830a073807343717031))).map Grid.toRows)
private def box27686_6_gram777_run0 : Option (Grid 12) := box27686_6_gram777_run0Rows.map Grid.ofRows
private theorem box27686_6_gram777_run0_eq : (box27686_6_gram776_left.bind (run row27686Orientation.signs 32 0xa983a341a480a94080a990a8a398a084a9838073a34198a087a084a0a4908490a940984080a4a0848493a983807398a087a084a0984084a58493a9838573807387a0a9408073a3415431403187a09830a073807343717031)) = box27686_6_gram777_run0 := by decide +kernel

private def box27686_6_gram777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram777_run0.bind (run row27686Orientation.signs 12 0xa983a341a480a94080a990a8a398a084a9838073a34198a0))).map Grid.toRows)
private def box27686_6_gram777_run32 : Option (Grid 12) := box27686_6_gram777_run32Rows.map Grid.ofRows
private theorem box27686_6_gram777_run32_eq : (box27686_6_gram777_run0.bind (run row27686Orientation.signs 12 0xa983a341a480a94080a990a8a398a084a9838073a34198a0)) = box27686_6_gram777_run32 := by decide +kernel

private theorem box27686_6_gram777_run : box27686_6_gram776_left.bind (run row27686Orientation.signs 44 0xa983a341a480a94080a990a8a398a084a9838073a34198a087a084a0a4908490a940984080a4a0848493a983807398a087a084a0984084a58493a9838573807387a0a9408073a3415431403187a09830a073807343717031) = box27686_6_gram777_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa983a341a480a94080a990a8a398a084a9838073a34198a087a084a0a4908490a940984080a4a0848493a983807398a087a084a0984084a58493a9838573807387a0a9408073a3415431403187a09830a073807343717031 box27686_6_gram777_run0_eq (box27686_6_gram777_run32_eq)

def box27686_6_gram777 : Tree 12 := .close 44 0xa983a341a480a94080a990a8a398a084a9838073a34198a087a084a0a4908490a940984080a4a0848493a983807398a087a084a0984084a58493a9838573807387a0a9408073a3415431403187a09830a073807343717031
private theorem box27686_6_gram777_checked : box27686_6_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram776_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram777_run (by decide +kernel)

private def box27686_6_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram776_right.bind (run row27686Orientation.signs 15 0xa094a98398a0a940984084a7a3758493a983a07380734371873175317031))).map Grid.toRows)
private def box27686_6_gram778_run0 : Option (Grid 12) := box27686_6_gram778_run0Rows.map Grid.ofRows
private theorem box27686_6_gram778_run0_eq : (box27686_6_gram776_right.bind (run row27686Orientation.signs 15 0xa094a98398a0a940984084a7a3758493a983a07380734371873175317031)) = box27686_6_gram778_run0 := by decide +kernel

private theorem box27686_6_gram778_run : box27686_6_gram776_right.bind (run row27686Orientation.signs 15 0xa094a98398a0a940984084a7a3758493a983a07380734371873175317031) = box27686_6_gram778_run0 :=
  box27686_6_gram778_run0_eq

def box27686_6_gram778 : Tree 12 := .close 15 0xa094a98398a0a940984084a7a3758493a983a07380734371873175317031
private theorem box27686_6_gram778_checked : box27686_6_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram776_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram778_run (by decide +kernel)

def box27686_6_gram776 : Tree 12 := .split 6 0xa3414351547175a1a471a051 3 7 (72239506832321) box27686_6_gram777 box27686_6_gram778
private theorem box27686_6_gram776_checked : box27686_6_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram775_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram776_run box27686_6_gram776_left_eq box27686_6_gram776_right_eq box27686_6_gram777_checked box27686_6_gram778_checked

private def box27686_6_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram775_right.bind (run row27686Orientation.signs 27 0x4031a49043a7a983a073a341403198a0a94098408493a98380734351983084a7a37587a380a3a07354715371a37575a1a471a051a341))).map Grid.toRows)
private def box27686_6_gram779_run0 : Option (Grid 12) := box27686_6_gram779_run0Rows.map Grid.ofRows
private theorem box27686_6_gram779_run0_eq : (box27686_6_gram775_right.bind (run row27686Orientation.signs 27 0x4031a49043a7a983a073a341403198a0a94098408493a98380734351983084a7a37587a380a3a07354715371a37575a1a471a051a341)) = box27686_6_gram779_run0 := by decide +kernel

private theorem box27686_6_gram779_run : box27686_6_gram775_right.bind (run row27686Orientation.signs 27 0x4031a49043a7a983a073a341403198a0a94098408493a98380734351983084a7a37587a380a3a07354715371a37575a1a471a051a341) = box27686_6_gram779_run0 :=
  box27686_6_gram779_run0_eq

private def box27686_6_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram779_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram779_left : Option (Grid 12) := box27686_6_gram779_leftRows.map Grid.ofRows
private theorem box27686_6_gram779_left_eq : splitChild? row27686Orientation.signs box27686_6_gram779_run0 0 0 3 7 (72239506832321) false = box27686_6_gram779_left := by decide +kernel

private def box27686_6_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram779_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram779_right : Option (Grid 12) := box27686_6_gram779_rightRows.map Grid.ofRows
private theorem box27686_6_gram779_right_eq : splitChild? row27686Orientation.signs box27686_6_gram779_run0 0 0 3 7 (72239506832321) true = box27686_6_gram779_right := by decide +kernel

private def box27686_6_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram779_left.bind (run row27686Orientation.signs 27 0x93a8a37598a375a3a9835371a341a940984084a743a7a37587a375a390a38493a983a073a3414031a490a94043a7a375a07353717031))).map Grid.toRows)
private def box27686_6_gram780_run0 : Option (Grid 12) := box27686_6_gram780_run0Rows.map Grid.ofRows
private theorem box27686_6_gram780_run0_eq : (box27686_6_gram779_left.bind (run row27686Orientation.signs 27 0x93a8a37598a375a3a9835371a341a940984084a743a7a37587a375a390a38493a983a073a3414031a490a94043a7a375a07353717031)) = box27686_6_gram780_run0 := by decide +kernel

private theorem box27686_6_gram780_run : box27686_6_gram779_left.bind (run row27686Orientation.signs 27 0x93a8a37598a375a3a9835371a341a940984084a743a7a37587a375a390a38493a983a073a3414031a490a94043a7a375a07353717031) = box27686_6_gram780_run0 :=
  box27686_6_gram780_run0_eq

def box27686_6_gram780 : Tree 12 := .close 27 0x93a8a37598a375a3a9835371a341a940984084a743a7a37587a375a390a38493a983a073a3414031a490a94043a7a375a07353717031
private theorem box27686_6_gram780_checked : box27686_6_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram779_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram780_run (by decide +kernel)

private def box27686_6_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram779_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_6_gram781_run0 : Option (Grid 12) := box27686_6_gram781_run0Rows.map Grid.ofRows
private theorem box27686_6_gram781_run0_eq : (box27686_6_gram779_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_6_gram781_run0 := by decide +kernel

private theorem box27686_6_gram781_run : box27686_6_gram779_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_6_gram781_run0 :=
  box27686_6_gram781_run0_eq

def box27686_6_gram781 : Tree 12 := .close 2 0x71a57531
private theorem box27686_6_gram781_checked : box27686_6_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram779_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram781_run (by decide +kernel)

def box27686_6_gram779 : Tree 12 := .split 27 0x4031a49043a7a983a073a341403198a0a94098408493a98380734351983084a7a37587a380a3a07354715371a37575a1a471a051a341 3 7 (72239506832321) box27686_6_gram780 box27686_6_gram781
private theorem box27686_6_gram779_checked : box27686_6_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram775_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram779_run box27686_6_gram779_left_eq box27686_6_gram779_right_eq box27686_6_gram780_checked box27686_6_gram781_checked

def box27686_6_gram775 : Tree 12 := .split 9 0x43514375a974507375a1a471547175317031 1 10 (134486167441727) box27686_6_gram776 box27686_6_gram779
private theorem box27686_6_gram775_checked : box27686_6_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram774_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram775_run box27686_6_gram775_left_eq box27686_6_gram775_right_eq box27686_6_gram776_checked box27686_6_gram779_checked

private def box27686_6_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram774_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031))).map Grid.toRows)
private def box27686_6_gram782_run0 : Option (Grid 12) := box27686_6_gram782_run0Rows.map Grid.ofRows
private theorem box27686_6_gram782_run0_eq : (box27686_6_gram774_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031)) = box27686_6_gram782_run0 := by decide +kernel

private theorem box27686_6_gram782_run : box27686_6_gram774_right.bind (run row27686Orientation.signs 6 0x4351a9419541a47154717031) = box27686_6_gram782_run0 :=
  box27686_6_gram782_run0_eq

private def box27686_6_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram782_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram782_left : Option (Grid 12) := box27686_6_gram782_leftRows.map Grid.ofRows
private theorem box27686_6_gram782_left_eq : splitChild? row27686Orientation.signs box27686_6_gram782_run0 0 0 1 10 (134486167441727) false = box27686_6_gram782_left := by decide +kernel

private def box27686_6_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram782_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram782_right : Option (Grid 12) := box27686_6_gram782_rightRows.map Grid.ofRows
private theorem box27686_6_gram782_right_eq : splitChild? row27686Orientation.signs box27686_6_gram782_run0 0 0 1 10 (134486167441727) true = box27686_6_gram782_right := by decide +kernel

private def box27686_6_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram782_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_6_gram783_run0 : Option (Grid 12) := box27686_6_gram783_run0Rows.map Grid.ofRows
private theorem box27686_6_gram783_run0_eq : (box27686_6_gram782_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_6_gram783_run0 := by decide +kernel

private theorem box27686_6_gram783_run : box27686_6_gram782_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_6_gram783_run0 :=
  box27686_6_gram783_run0_eq

private def box27686_6_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram783_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram783_left : Option (Grid 12) := box27686_6_gram783_leftRows.map Grid.ofRows
private theorem box27686_6_gram783_left_eq : splitChild? row27686Orientation.signs box27686_6_gram783_run0 0 0 3 7 (72239506832321) false = box27686_6_gram783_left := by decide +kernel

private def box27686_6_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram783_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram783_right : Option (Grid 12) := box27686_6_gram783_rightRows.map Grid.ofRows
private theorem box27686_6_gram783_right_eq : splitChild? row27686Orientation.signs box27686_6_gram783_run0 0 0 3 7 (72239506832321) true = box27686_6_gram783_right := by decide +kernel

private def box27686_6_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram783_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_6_gram784_run0 : Option (Grid 12) := box27686_6_gram784_run0Rows.map Grid.ofRows
private theorem box27686_6_gram784_run0_eq : (box27686_6_gram783_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_6_gram784_run0 := by decide +kernel

private theorem box27686_6_gram784_run : box27686_6_gram783_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_6_gram784_run0 :=
  box27686_6_gram784_run0_eq

private def box27686_6_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram784_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram784_left : Option (Grid 12) := box27686_6_gram784_leftRows.map Grid.ofRows
private theorem box27686_6_gram784_left_eq : splitChild? row27686Orientation.signs box27686_6_gram784_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram784_left := by decide +kernel

private def box27686_6_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram784_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram784_right : Option (Grid 12) := box27686_6_gram784_rightRows.map Grid.ofRows
private theorem box27686_6_gram784_right_eq : splitChild? row27686Orientation.signs box27686_6_gram784_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram784_right := by decide +kernel

private def box27686_6_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram784_left.bind (run row27686Orientation.signs 21 0x93a8a39898a3a9839873a34198a0a94098409740843087a380a38493a983a073a471a371437197417031))).map Grid.toRows)
private def box27686_6_gram785_run0 : Option (Grid 12) := box27686_6_gram785_run0Rows.map Grid.ofRows
private theorem box27686_6_gram785_run0_eq : (box27686_6_gram784_left.bind (run row27686Orientation.signs 21 0x93a8a39898a3a9839873a34198a0a94098409740843087a380a38493a983a073a471a371437197417031)) = box27686_6_gram785_run0 := by decide +kernel

private theorem box27686_6_gram785_run : box27686_6_gram784_left.bind (run row27686Orientation.signs 21 0x93a8a39898a3a9839873a34198a0a94098409740843087a380a38493a983a073a471a371437197417031) = box27686_6_gram785_run0 :=
  box27686_6_gram785_run0_eq

def box27686_6_gram785 : Tree 12 := .close 21 0x93a8a39898a3a9839873a34198a0a94098409740843087a380a38493a983a073a471a371437197417031
private theorem box27686_6_gram785_checked : box27686_6_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram784_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram785_run (by decide +kernel)

private def box27686_6_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram784_right.bind (run row27686Orientation.signs 32 0x84318490981043a8409884a743a781a7a487a3879174907497839873807387a1874184a787a381939873874184a0a490a940974091408493a983a07380739871a3414031974087a39143a471a371437197317031))).map Grid.toRows)
private def box27686_6_gram786_run0 : Option (Grid 12) := box27686_6_gram786_run0Rows.map Grid.ofRows
private theorem box27686_6_gram786_run0_eq : (box27686_6_gram784_right.bind (run row27686Orientation.signs 32 0x84318490981043a8409884a743a781a7a487a3879174907497839873807387a1874184a787a381939873874184a0a490a940974091408493a983a07380739871a3414031974087a39143a471a371437197317031)) = box27686_6_gram786_run0 := by decide +kernel

private def box27686_6_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram786_run0.bind (run row27686Orientation.signs 10 0x84318490981043a8409884a743a781a7a487a387))).map Grid.toRows)
private def box27686_6_gram786_run32 : Option (Grid 12) := box27686_6_gram786_run32Rows.map Grid.ofRows
private theorem box27686_6_gram786_run32_eq : (box27686_6_gram786_run0.bind (run row27686Orientation.signs 10 0x84318490981043a8409884a743a781a7a487a387)) = box27686_6_gram786_run32 := by decide +kernel

private theorem box27686_6_gram786_run : box27686_6_gram784_right.bind (run row27686Orientation.signs 42 0x84318490981043a8409884a743a781a7a487a3879174907497839873807387a1874184a787a381939873874184a0a490a940974091408493a983a07380739871a3414031974087a39143a471a371437197317031) = box27686_6_gram786_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x84318490981043a8409884a743a781a7a487a3879174907497839873807387a1874184a787a381939873874184a0a490a940974091408493a983a07380739871a3414031974087a39143a471a371437197317031 box27686_6_gram786_run0_eq (box27686_6_gram786_run32_eq)

def box27686_6_gram786 : Tree 12 := .close 42 0x84318490981043a8409884a743a781a7a487a3879174907497839873807387a1874184a787a381939873874184a0a490a940974091408493a983a07380739871a3414031974087a39143a471a371437197317031
private theorem box27686_6_gram786_checked : box27686_6_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram784_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram786_run (by decide +kernel)

def box27686_6_gram784 : Tree 12 := .split 3 0x403191434371 1 7 (-75657216299185) box27686_6_gram785 box27686_6_gram786
private theorem box27686_6_gram784_checked : box27686_6_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram783_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram784_run box27686_6_gram784_left_eq box27686_6_gram784_right_eq box27686_6_gram785_checked box27686_6_gram786_checked

private theorem box27686_6_gram787_run : box27686_6_gram783_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram783_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram783_right

private def box27686_6_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram783_right 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram787_left : Option (Grid 12) := box27686_6_gram787_leftRows.map Grid.ofRows
private theorem box27686_6_gram787_left_eq : splitChild? row27686Orientation.signs box27686_6_gram783_right 0 0 1 7 (-75657216299185) false = box27686_6_gram787_left := by decide +kernel

private def box27686_6_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram783_right 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram787_right : Option (Grid 12) := box27686_6_gram787_rightRows.map Grid.ofRows
private theorem box27686_6_gram787_right_eq : splitChild? row27686Orientation.signs box27686_6_gram783_right 0 0 1 7 (-75657216299185) true = box27686_6_gram787_right := by decide +kernel

private def box27686_6_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram787_left.bind (run row27686Orientation.signs 22 0x87a18730813080a4a08484938073403198a084a0a940984084a787a380a38493a983a073a471a37143717031))).map Grid.toRows)
private def box27686_6_gram788_run0 : Option (Grid 12) := box27686_6_gram788_run0Rows.map Grid.ofRows
private theorem box27686_6_gram788_run0_eq : (box27686_6_gram787_left.bind (run row27686Orientation.signs 22 0x87a18730813080a4a08484938073403198a084a0a940984084a787a380a38493a983a073a471a37143717031)) = box27686_6_gram788_run0 := by decide +kernel

private theorem box27686_6_gram788_run : box27686_6_gram787_left.bind (run row27686Orientation.signs 22 0x87a18730813080a4a08484938073403198a084a0a940984084a787a380a38493a983a073a471a37143717031) = box27686_6_gram788_run0 :=
  box27686_6_gram788_run0_eq

def box27686_6_gram788 : Tree 12 := .close 22 0x87a18730813080a4a08484938073403198a084a0a940984084a787a380a38493a983a073a471a37143717031
private theorem box27686_6_gram788_checked : box27686_6_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram787_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram788_run (by decide +kernel)

private def box27686_6_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram787_right.bind (run row27686Orientation.signs 27 0x93a8a39898a3a983a39898a0a940a0848493a983807387a1403198a084a0a940984084a787a380a38493a983a073a471a37143717031))).map Grid.toRows)
private def box27686_6_gram789_run0 : Option (Grid 12) := box27686_6_gram789_run0Rows.map Grid.ofRows
private theorem box27686_6_gram789_run0_eq : (box27686_6_gram787_right.bind (run row27686Orientation.signs 27 0x93a8a39898a3a983a39898a0a940a0848493a983807387a1403198a084a0a940984084a787a380a38493a983a073a471a37143717031)) = box27686_6_gram789_run0 := by decide +kernel

private theorem box27686_6_gram789_run : box27686_6_gram787_right.bind (run row27686Orientation.signs 27 0x93a8a39898a3a983a39898a0a940a0848493a983807387a1403198a084a0a940984084a787a380a38493a983a073a471a37143717031) = box27686_6_gram789_run0 :=
  box27686_6_gram789_run0_eq

def box27686_6_gram789 : Tree 12 := .close 27 0x93a8a39898a3a983a39898a0a940a0848493a983807387a1403198a084a0a940984084a787a380a38493a983a073a471a37143717031
private theorem box27686_6_gram789_checked : box27686_6_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram787_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram789_run (by decide +kernel)

def box27686_6_gram787 : Tree 12 := .split 0 0x0 1 7 (-75657216299185) box27686_6_gram788 box27686_6_gram789
private theorem box27686_6_gram787_checked : box27686_6_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram783_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram787_run box27686_6_gram787_left_eq box27686_6_gram787_right_eq box27686_6_gram788_checked box27686_6_gram789_checked

def box27686_6_gram783 : Tree 12 := .split 3 0xa051507375a1 3 7 (72239506832321) box27686_6_gram784 box27686_6_gram787
private theorem box27686_6_gram783_checked : box27686_6_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram782_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram783_run box27686_6_gram783_left_eq box27686_6_gram783_right_eq box27686_6_gram784_checked box27686_6_gram787_checked

private def box27686_6_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram782_right.bind (run row27686Orientation.signs 3 0x923061a575a1))).map Grid.toRows)
private def box27686_6_gram790_run0 : Option (Grid 12) := box27686_6_gram790_run0Rows.map Grid.ofRows
private theorem box27686_6_gram790_run0_eq : (box27686_6_gram782_right.bind (run row27686Orientation.signs 3 0x923061a575a1)) = box27686_6_gram790_run0 := by decide +kernel

private theorem box27686_6_gram790_run : box27686_6_gram782_right.bind (run row27686Orientation.signs 3 0x923061a575a1) = box27686_6_gram790_run0 :=
  box27686_6_gram790_run0_eq

private def box27686_6_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram790_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram790_left : Option (Grid 12) := box27686_6_gram790_leftRows.map Grid.ofRows
private theorem box27686_6_gram790_left_eq : splitChild? row27686Orientation.signs box27686_6_gram790_run0 0 0 3 7 (72239506832321) false = box27686_6_gram790_left := by decide +kernel

private def box27686_6_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram790_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram790_right : Option (Grid 12) := box27686_6_gram790_rightRows.map Grid.ofRows
private theorem box27686_6_gram790_right_eq : splitChild? row27686Orientation.signs box27686_6_gram790_run0 0 0 3 7 (72239506832321) true = box27686_6_gram790_right := by decide +kernel

private theorem box27686_6_gram791_run : box27686_6_gram790_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram790_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram790_left

private def box27686_6_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram790_left 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram791_left : Option (Grid 12) := box27686_6_gram791_leftRows.map Grid.ofRows
private theorem box27686_6_gram791_left_eq : splitChild? row27686Orientation.signs box27686_6_gram790_left 0 0 1 7 (-75657216299185) false = box27686_6_gram791_left := by decide +kernel

private def box27686_6_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram790_left 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram791_right : Option (Grid 12) := box27686_6_gram791_rightRows.map Grid.ofRows
private theorem box27686_6_gram791_right_eq : splitChild? row27686Orientation.signs box27686_6_gram790_left 0 0 1 7 (-75657216299185) true = box27686_6_gram791_right := by decide +kernel

private def box27686_6_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram791_left.bind (run row27686Orientation.signs 23 0x87938493a9409840974084a787a3a341403132708493a0738073507398539543a4715471a3715371437197317031))).map Grid.toRows)
private def box27686_6_gram792_run0 : Option (Grid 12) := box27686_6_gram792_run0Rows.map Grid.ofRows
private theorem box27686_6_gram792_run0_eq : (box27686_6_gram791_left.bind (run row27686Orientation.signs 23 0x87938493a9409840974084a787a3a341403132708493a0738073507398539543a4715471a3715371437197317031)) = box27686_6_gram792_run0 := by decide +kernel

private theorem box27686_6_gram792_run : box27686_6_gram791_left.bind (run row27686Orientation.signs 23 0x87938493a9409840974084a787a3a341403132708493a0738073507398539543a4715471a3715371437197317031) = box27686_6_gram792_run0 :=
  box27686_6_gram792_run0_eq

private def box27686_6_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram792_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram792_left : Option (Grid 12) := box27686_6_gram792_leftRows.map Grid.ofRows
private theorem box27686_6_gram792_left_eq : splitChild? row27686Orientation.signs box27686_6_gram792_run0 0 0 1 10 (146251957670235) false = box27686_6_gram792_left := by decide +kernel

private def box27686_6_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram792_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram792_right : Option (Grid 12) := box27686_6_gram792_rightRows.map Grid.ofRows
private theorem box27686_6_gram792_right_eq : splitChild? row27686Orientation.signs box27686_6_gram792_run0 0 0 1 10 (146251957670235) true = box27686_6_gram792_right := by decide +kernel

private def box27686_6_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram792_left.bind (run row27686Orientation.signs 9 0xa09490a3a983a341a940984084a7a471a051))).map Grid.toRows)
private def box27686_6_gram793_run0 : Option (Grid 12) := box27686_6_gram793_run0Rows.map Grid.ofRows
private theorem box27686_6_gram793_run0_eq : (box27686_6_gram792_left.bind (run row27686Orientation.signs 9 0xa09490a3a983a341a940984084a7a471a051)) = box27686_6_gram793_run0 := by decide +kernel

private theorem box27686_6_gram793_run : box27686_6_gram792_left.bind (run row27686Orientation.signs 9 0xa09490a3a983a341a940984084a7a471a051) = box27686_6_gram793_run0 :=
  box27686_6_gram793_run0_eq

def box27686_6_gram793 : Tree 12 := .close 9 0xa09490a3a983a341a940984084a7a471a051
private theorem box27686_6_gram793_checked : box27686_6_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram792_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram793_run (by decide +kernel)

private def box27686_6_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram792_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b2a3b193b573a341a621b39843a732a761a5b79498a3a9839783a27321739143b792a341a62192a032a021a0a9409840974084a743a761a597a387a390a380a3a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_6_gram794_run0 : Option (Grid 12) := box27686_6_gram794_run0Rows.map Grid.ofRows
private theorem box27686_6_gram794_run0_eq : (box27686_6_gram792_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b2a3b193b573a341a621b39843a732a761a5b79498a3a9839783a27321739143b792a341a62192a032a021a0a9409840974084a743a761a597a387a390a380a3a983a273a07375a1a471a051a341)) = box27686_6_gram794_run0 := by decide +kernel

private def box27686_6_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram794_run0.bind (run row27686Orientation.signs 11 0x21b6b1a561a5ba65b2a3b193b573a341a621b39843a7))).map Grid.toRows)
private def box27686_6_gram794_run32 : Option (Grid 12) := box27686_6_gram794_run32Rows.map Grid.ofRows
private theorem box27686_6_gram794_run32_eq : (box27686_6_gram794_run0.bind (run row27686Orientation.signs 11 0x21b6b1a561a5ba65b2a3b193b573a341a621b39843a7)) = box27686_6_gram794_run32 := by decide +kernel

private theorem box27686_6_gram794_run : box27686_6_gram792_right.bind (run row27686Orientation.signs 43 0x21b6b1a561a5ba65b2a3b193b573a341a621b39843a732a761a5b79498a3a9839783a27321739143b792a341a62192a032a021a0a9409840974084a743a761a597a387a390a380a3a983a273a07375a1a471a051a341) = box27686_6_gram794_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x21b6b1a561a5ba65b2a3b193b573a341a621b39843a732a761a5b79498a3a9839783a27321739143b792a341a62192a032a021a0a9409840974084a743a761a597a387a390a380a3a983a273a07375a1a471a051a341 box27686_6_gram794_run0_eq (box27686_6_gram794_run32_eq)

def box27686_6_gram794 : Tree 12 := .close 43 0x21b6b1a561a5ba65b2a3b193b573a341a621b39843a732a761a5b79498a3a9839783a27321739143b792a341a62192a032a021a0a9409840974084a743a761a597a387a390a380a3a983a273a07375a1a471a051a341
private theorem box27686_6_gram794_checked : box27686_6_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram792_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram794_run (by decide +kernel)

def box27686_6_gram792 : Tree 12 := .split 23 0x87938493a9409840974084a787a3a341403132708493a0738073507398539543a4715471a3715371437197317031 1 10 (146251957670235) box27686_6_gram793 box27686_6_gram794
private theorem box27686_6_gram792_checked : box27686_6_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram791_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram792_run box27686_6_gram792_left_eq box27686_6_gram792_right_eq box27686_6_gram793_checked box27686_6_gram794_checked

private def box27686_6_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram791_right.bind (run row27686Orientation.signs 14 0x637276a29740a2735031403132705073a471a3715371437197317031))).map Grid.toRows)
private def box27686_6_gram795_run0 : Option (Grid 12) := box27686_6_gram795_run0Rows.map Grid.ofRows
private theorem box27686_6_gram795_run0_eq : (box27686_6_gram791_right.bind (run row27686Orientation.signs 14 0x637276a29740a2735031403132705073a471a3715371437197317031)) = box27686_6_gram795_run0 := by decide +kernel

private theorem box27686_6_gram795_run : box27686_6_gram791_right.bind (run row27686Orientation.signs 14 0x637276a29740a2735031403132705073a471a3715371437197317031) = box27686_6_gram795_run0 :=
  box27686_6_gram795_run0_eq

private def box27686_6_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram795_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram795_left : Option (Grid 12) := box27686_6_gram795_leftRows.map Grid.ofRows
private theorem box27686_6_gram795_left_eq : splitChild? row27686Orientation.signs box27686_6_gram795_run0 0 0 1 10 (146251957670235) false = box27686_6_gram795_left := by decide +kernel

private def box27686_6_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram795_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram795_right : Option (Grid 12) := box27686_6_gram795_rightRows.map Grid.ofRows
private theorem box27686_6_gram795_right_eq : splitChild? row27686Orientation.signs box27686_6_gram795_run0 0 0 1 10 (146251957670235) true = box27686_6_gram795_right := by decide +kernel

private def box27686_6_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram795_left.bind (run row27686Orientation.signs 26 0x52b6b2a3b573b7929740b398b79498a397a392a390a3a9839873a27352735371a34198a092a0a94087a380a375a1a471a371a051))).map Grid.toRows)
private def box27686_6_gram796_run0 : Option (Grid 12) := box27686_6_gram796_run0Rows.map Grid.ofRows
private theorem box27686_6_gram796_run0_eq : (box27686_6_gram795_left.bind (run row27686Orientation.signs 26 0x52b6b2a3b573b7929740b398b79498a397a392a390a3a9839873a27352735371a34198a092a0a94087a380a375a1a471a371a051)) = box27686_6_gram796_run0 := by decide +kernel

private theorem box27686_6_gram796_run : box27686_6_gram795_left.bind (run row27686Orientation.signs 26 0x52b6b2a3b573b7929740b398b79498a397a392a390a3a9839873a27352735371a34198a092a0a94087a380a375a1a471a371a051) = box27686_6_gram796_run0 :=
  box27686_6_gram796_run0_eq

def box27686_6_gram796 : Tree 12 := .close 26 0x52b6b2a3b573b7929740b398b79498a397a392a390a3a9839873a27352735371a34198a092a0a94087a380a375a1a471a371a051
private theorem box27686_6_gram796_checked : box27686_6_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram795_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram796_run (by decide +kernel)

private def box27686_6_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram795_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a582a38193a9839873a2738273217396729571a341a621862192a032a0a94098409740914084a743a782a732a721a761a587a3a273827321738073a65376539143904363525371a341403132a043a7a67587a3a273527375a1a471a051a341))).map Grid.toRows)
private def box27686_6_gram797_run0 : Option (Grid 12) := box27686_6_gram797_run0Rows.map Grid.ofRows
private theorem box27686_6_gram797_run0_eq : (box27686_6_gram795_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a582a38193a9839873a2738273217396729571a341a621862192a032a0a94098409740914084a743a782a732a721a761a587a3a273827321738073a65376539143904363525371a341403132a043a7a67587a3a273527375a1a471a051a341)) = box27686_6_gram797_run0 := by decide +kernel

private def box27686_6_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram797_run0.bind (run row27686Orientation.signs 20 0x826186b996b896a561a582a38193a9839873a2738273217396729571a341a621862192a032a0a940))).map Grid.toRows)
private def box27686_6_gram797_run32 : Option (Grid 12) := box27686_6_gram797_run32Rows.map Grid.ofRows
private theorem box27686_6_gram797_run32_eq : (box27686_6_gram797_run0.bind (run row27686Orientation.signs 20 0x826186b996b896a561a582a38193a9839873a2738273217396729571a341a621862192a032a0a940)) = box27686_6_gram797_run32 := by decide +kernel

private theorem box27686_6_gram797_run : box27686_6_gram795_right.bind (run row27686Orientation.signs 52 0x826186b996b896a561a582a38193a9839873a2738273217396729571a341a621862192a032a0a94098409740914084a743a782a732a721a761a587a3a273827321738073a65376539143904363525371a341403132a043a7a67587a3a273527375a1a471a051a341) = box27686_6_gram797_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x826186b996b896a561a582a38193a9839873a2738273217396729571a341a621862192a032a0a94098409740914084a743a782a732a721a761a587a3a273827321738073a65376539143904363525371a341403132a043a7a67587a3a273527375a1a471a051a341 box27686_6_gram797_run0_eq (box27686_6_gram797_run32_eq)

def box27686_6_gram797 : Tree 12 := .close 52 0x826186b996b896a561a582a38193a9839873a2738273217396729571a341a621862192a032a0a94098409740914084a743a782a732a721a761a587a3a273827321738073a65376539143904363525371a341403132a043a7a67587a3a273527375a1a471a051a341
private theorem box27686_6_gram797_checked : box27686_6_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram795_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram797_run (by decide +kernel)

def box27686_6_gram795 : Tree 12 := .split 14 0x637276a29740a2735031403132705073a471a3715371437197317031 1 10 (146251957670235) box27686_6_gram796 box27686_6_gram797
private theorem box27686_6_gram795_checked : box27686_6_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram791_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram795_run box27686_6_gram795_left_eq box27686_6_gram795_right_eq box27686_6_gram796_checked box27686_6_gram797_checked

def box27686_6_gram791 : Tree 12 := .split 0 0x0 1 7 (-75657216299185) box27686_6_gram792 box27686_6_gram795
private theorem box27686_6_gram791_checked : box27686_6_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram790_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram791_run box27686_6_gram791_left_eq box27686_6_gram791_right_eq box27686_6_gram792_checked box27686_6_gram795_checked

private def box27686_6_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram790_right.bind (run row27686Orientation.signs 6 0xa05140313270507343717031))).map Grid.toRows)
private def box27686_6_gram798_run0 : Option (Grid 12) := box27686_6_gram798_run0Rows.map Grid.ofRows
private theorem box27686_6_gram798_run0_eq : (box27686_6_gram790_right.bind (run row27686Orientation.signs 6 0xa05140313270507343717031)) = box27686_6_gram798_run0 := by decide +kernel

private theorem box27686_6_gram798_run : box27686_6_gram790_right.bind (run row27686Orientation.signs 6 0xa05140313270507343717031) = box27686_6_gram798_run0 :=
  box27686_6_gram798_run0_eq

private def box27686_6_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram798_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram798_left : Option (Grid 12) := box27686_6_gram798_leftRows.map Grid.ofRows
private theorem box27686_6_gram798_left_eq : splitChild? row27686Orientation.signs box27686_6_gram798_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram798_left := by decide +kernel

private def box27686_6_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram798_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram798_right : Option (Grid 12) := box27686_6_gram798_rightRows.map Grid.ofRows
private theorem box27686_6_gram798_right_eq : splitChild? row27686Orientation.signs box27686_6_gram798_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram798_right := by decide +kernel

private def box27686_6_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram798_left.bind (run row27686Orientation.signs 32 0x6082607276816081826182a086b996b861a598a396a38193917380736352a621862182a0a94086b982a761a5917498a387a387938193a98397839873a273527391732173a073807396726372a3518741a62192a0a4903270a9409740a37597a387a392a38493a983a2732173a0737653637253717051a3415031403198a03270a940984084a7a675a37587a3a073807376539143637275a1a471a3716371537143713271705175317031))).map Grid.toRows)
private def box27686_6_gram799_run0 : Option (Grid 12) := box27686_6_gram799_run0Rows.map Grid.ofRows
private theorem box27686_6_gram799_run0_eq : (box27686_6_gram798_left.bind (run row27686Orientation.signs 32 0x6082607276816081826182a086b996b861a598a396a38193917380736352a621862182a0a94086b982a761a5917498a387a387938193a98397839873a273527391732173a073807396726372a3518741a62192a0a4903270a9409740a37597a387a392a38493a983a2732173a0737653637253717051a3415031403198a03270a940984084a7a675a37587a3a073807376539143637275a1a471a3716371537143713271705175317031)) = box27686_6_gram799_run0 := by decide +kernel

private def box27686_6_gram799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram799_run0.bind (run row27686Orientation.signs 32 0x6082607276816081826182a086b996b861a598a396a38193917380736352a621862182a0a94086b982a761a5917498a387a387938193a98397839873a273527391732173a073807396726372a3518741a62192a0a4903270a9409740a37597a387a392a38493a983a273))).map Grid.toRows)
private def box27686_6_gram799_run32 : Option (Grid 12) := box27686_6_gram799_run32Rows.map Grid.ofRows
private theorem box27686_6_gram799_run32_eq : (box27686_6_gram799_run0.bind (run row27686Orientation.signs 32 0x6082607276816081826182a086b996b861a598a396a38193917380736352a621862182a0a94086b982a761a5917498a387a387938193a98397839873a273527391732173a073807396726372a3518741a62192a0a4903270a9409740a37597a387a392a38493a983a273)) = box27686_6_gram799_run32 := by decide +kernel

private def box27686_6_gram799_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram799_run32.bind (run row27686Orientation.signs 21 0x6082607276816081826182a086b996b861a598a396a38193917380736352a621862182a0a94086b982a7))).map Grid.toRows)
private def box27686_6_gram799_run64 : Option (Grid 12) := box27686_6_gram799_run64Rows.map Grid.ofRows
private theorem box27686_6_gram799_run64_eq : (box27686_6_gram799_run32.bind (run row27686Orientation.signs 21 0x6082607276816081826182a086b996b861a598a396a38193917380736352a621862182a0a94086b982a7)) = box27686_6_gram799_run64 := by decide +kernel

private theorem box27686_6_gram799_run : box27686_6_gram798_left.bind (run row27686Orientation.signs 85 0x6082607276816081826182a086b996b861a598a396a38193917380736352a621862182a0a94086b982a761a5917498a387a387938193a98397839873a273527391732173a073807396726372a3518741a62192a0a4903270a9409740a37597a387a392a38493a983a2732173a0737653637253717051a3415031403198a03270a940984084a7a675a37587a3a073807376539143637275a1a471a3716371537143713271705175317031) = box27686_6_gram799_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x6082607276816081826182a086b996b861a598a396a38193917380736352a621862182a0a94086b982a761a5917498a387a387938193a98397839873a273527391732173a073807396726372a3518741a62192a0a4903270a9409740a37597a387a392a38493a983a2732173a0737653637253717051a3415031403198a03270a940984084a7a675a37587a3a073807376539143637275a1a471a3716371537143713271705175317031 box27686_6_gram799_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x6082607276816081826182a086b996b861a598a396a38193917380736352a621862182a0a94086b982a761a5917498a387a387938193a98397839873a273527391732173a073807396726372a3518741a62192a0a4903270a9409740a37597a387a392a38493a983a273 box27686_6_gram799_run32_eq (box27686_6_gram799_run64_eq))

def box27686_6_gram799 : Tree 12 := .close 85 0x6082607276816081826182a086b996b861a598a396a38193917380736352a621862182a0a94086b982a761a5917498a387a387938193a98397839873a273527391732173a073807396726372a3518741a62192a0a4903270a9409740a37597a387a392a38493a983a2732173a0737653637253717051a3415031403198a03270a940984084a7a675a37587a3a073807376539143637275a1a471a3716371537143713271705175317031
private theorem box27686_6_gram799_checked : box27686_6_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram798_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram799_run (by decide +kernel)

private def box27686_6_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram798_right.bind (run row27686Orientation.signs 12 0x5031984053714031327084a7807387a175a1a47143717031))).map Grid.toRows)
private def box27686_6_gram800_run0 : Option (Grid 12) := box27686_6_gram800_run0Rows.map Grid.ofRows
private theorem box27686_6_gram800_run0_eq : (box27686_6_gram798_right.bind (run row27686Orientation.signs 12 0x5031984053714031327084a7807387a175a1a47143717031)) = box27686_6_gram800_run0 := by decide +kernel

private theorem box27686_6_gram800_run : box27686_6_gram798_right.bind (run row27686Orientation.signs 12 0x5031984053714031327084a7807387a175a1a47143717031) = box27686_6_gram800_run0 :=
  box27686_6_gram800_run0_eq

private def box27686_6_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram800_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram800_left : Option (Grid 12) := box27686_6_gram800_leftRows.map Grid.ofRows
private theorem box27686_6_gram800_left_eq : splitChild? row27686Orientation.signs box27686_6_gram800_run0 0 0 1 10 (146251957670235) false = box27686_6_gram800_left := by decide +kernel

private def box27686_6_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram800_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram800_right : Option (Grid 12) := box27686_6_gram800_rightRows.map Grid.ofRows
private theorem box27686_6_gram800_right_eq : splitChild? row27686Orientation.signs box27686_6_gram800_run0 0 0 1 10 (146251957670235) true = box27686_6_gram800_right := by decide +kernel

private def box27686_6_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram800_left.bind (run row27686Orientation.signs 32 0x218686a561a5a69385738273635287a186b963b996b852b6b2a38193b5739173b7929672862192a032a021a0a980a94098409740b39884a782a7b794917498a390a39783a27382735273807376929672637287a1a0518741a3415031403198a084a092a03270a940974043a790a384938193a9839783a2738073914353717051a341403198a0a94043a787a380a3a98375a1a471a371a051))).map Grid.toRows)
private def box27686_6_gram801_run0 : Option (Grid 12) := box27686_6_gram801_run0Rows.map Grid.ofRows
private theorem box27686_6_gram801_run0_eq : (box27686_6_gram800_left.bind (run row27686Orientation.signs 32 0x218686a561a5a69385738273635287a186b963b996b852b6b2a38193b5739173b7929672862192a032a021a0a980a94098409740b39884a782a7b794917498a390a39783a27382735273807376929672637287a1a0518741a3415031403198a084a092a03270a940974043a790a384938193a9839783a2738073914353717051a341403198a0a94043a787a380a3a98375a1a471a371a051)) = box27686_6_gram801_run0 := by decide +kernel

private def box27686_6_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram801_run0.bind (run row27686Orientation.signs 32 0x218686a561a5a69385738273635287a186b963b996b852b6b2a38193b5739173b7929672862192a032a021a0a980a94098409740b39884a782a7b794917498a390a39783a27382735273807376929672637287a1a0518741))).map Grid.toRows)
private def box27686_6_gram801_run32 : Option (Grid 12) := box27686_6_gram801_run32Rows.map Grid.ofRows
private theorem box27686_6_gram801_run32_eq : (box27686_6_gram801_run0.bind (run row27686Orientation.signs 32 0x218686a561a5a69385738273635287a186b963b996b852b6b2a38193b5739173b7929672862192a032a021a0a980a94098409740b39884a782a7b794917498a390a39783a27382735273807376929672637287a1a0518741)) = box27686_6_gram801_run32 := by decide +kernel

private def box27686_6_gram801_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram801_run32.bind (run row27686Orientation.signs 12 0x218686a561a5a69385738273635287a186b963b996b852b6))).map Grid.toRows)
private def box27686_6_gram801_run64 : Option (Grid 12) := box27686_6_gram801_run64Rows.map Grid.ofRows
private theorem box27686_6_gram801_run64_eq : (box27686_6_gram801_run32.bind (run row27686Orientation.signs 12 0x218686a561a5a69385738273635287a186b963b996b852b6)) = box27686_6_gram801_run64 := by decide +kernel

private theorem box27686_6_gram801_run : box27686_6_gram800_left.bind (run row27686Orientation.signs 76 0x218686a561a5a69385738273635287a186b963b996b852b6b2a38193b5739173b7929672862192a032a021a0a980a94098409740b39884a782a7b794917498a390a39783a27382735273807376929672637287a1a0518741a3415031403198a084a092a03270a940974043a790a384938193a9839783a2738073914353717051a341403198a0a94043a787a380a3a98375a1a471a371a051) = box27686_6_gram801_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x218686a561a5a69385738273635287a186b963b996b852b6b2a38193b5739173b7929672862192a032a021a0a980a94098409740b39884a782a7b794917498a390a39783a27382735273807376929672637287a1a0518741a3415031403198a084a092a03270a940974043a790a384938193a9839783a2738073914353717051a341403198a0a94043a787a380a3a98375a1a471a371a051 box27686_6_gram801_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x218686a561a5a69385738273635287a186b963b996b852b6b2a38193b5739173b7929672862192a032a021a0a980a94098409740b39884a782a7b794917498a390a39783a27382735273807376929672637287a1a0518741 box27686_6_gram801_run32_eq (box27686_6_gram801_run64_eq))

def box27686_6_gram801 : Tree 12 := .close 76 0x218686a561a5a69385738273635287a186b963b996b852b6b2a38193b5739173b7929672862192a032a021a0a980a94098409740b39884a782a7b794917498a390a39783a27382735273807376929672637287a1a0518741a3415031403198a084a092a03270a940974043a790a384938193a9839783a2738073914353717051a341403198a0a94043a787a380a3a98375a1a471a371a051
private theorem box27686_6_gram801_checked : box27686_6_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram800_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram801_run (by decide +kernel)

private def box27686_6_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram800_right.bind (run row27686Orientation.signs 32 0x9765975497a395a375a3a983a3828261a341762182a032a0a9409540213086b996a561a58193a983a2738073954391439043a351a05150314031a62132a098409540213084a743a732a761a587a380a38493a2735371a34154314031a62132a0a940213043a732a761a5a675a27375a154a1a471a051a341))).map Grid.toRows)
private def box27686_6_gram802_run0 : Option (Grid 12) := box27686_6_gram802_run0Rows.map Grid.ofRows
private theorem box27686_6_gram802_run0_eq : (box27686_6_gram800_right.bind (run row27686Orientation.signs 32 0x9765975497a395a375a3a983a3828261a341762182a032a0a9409540213086b996a561a58193a983a2738073954391439043a351a05150314031a62132a098409540213084a743a732a761a587a380a38493a2735371a34154314031a62132a0a940213043a732a761a5a675a27375a154a1a471a051a341)) = box27686_6_gram802_run0 := by decide +kernel

private def box27686_6_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram802_run0.bind (run row27686Orientation.signs 28 0x9765975497a395a375a3a983a3828261a341762182a032a0a9409540213086b996a561a58193a983a2738073954391439043a351a0515031))).map Grid.toRows)
private def box27686_6_gram802_run32 : Option (Grid 12) := box27686_6_gram802_run32Rows.map Grid.ofRows
private theorem box27686_6_gram802_run32_eq : (box27686_6_gram802_run0.bind (run row27686Orientation.signs 28 0x9765975497a395a375a3a983a3828261a341762182a032a0a9409540213086b996a561a58193a983a2738073954391439043a351a0515031)) = box27686_6_gram802_run32 := by decide +kernel

private theorem box27686_6_gram802_run : box27686_6_gram800_right.bind (run row27686Orientation.signs 60 0x9765975497a395a375a3a983a3828261a341762182a032a0a9409540213086b996a561a58193a983a2738073954391439043a351a05150314031a62132a098409540213084a743a732a761a587a380a38493a2735371a34154314031a62132a0a940213043a732a761a5a675a27375a154a1a471a051a341) = box27686_6_gram802_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x9765975497a395a375a3a983a3828261a341762182a032a0a9409540213086b996a561a58193a983a2738073954391439043a351a05150314031a62132a098409540213084a743a732a761a587a380a38493a2735371a34154314031a62132a0a940213043a732a761a5a675a27375a154a1a471a051a341 box27686_6_gram802_run0_eq (box27686_6_gram802_run32_eq)

def box27686_6_gram802 : Tree 12 := .close 60 0x9765975497a395a375a3a983a3828261a341762182a032a0a9409540213086b996a561a58193a983a2738073954391439043a351a05150314031a62132a098409540213084a743a732a761a587a380a38493a2735371a34154314031a62132a0a940213043a732a761a5a675a27375a154a1a471a051a341
private theorem box27686_6_gram802_checked : box27686_6_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram800_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram802_run (by decide +kernel)

def box27686_6_gram800 : Tree 12 := .split 12 0x5031984053714031327084a7807387a175a1a47143717031 1 10 (146251957670235) box27686_6_gram801 box27686_6_gram802
private theorem box27686_6_gram800_checked : box27686_6_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram798_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram800_run box27686_6_gram800_left_eq box27686_6_gram800_right_eq box27686_6_gram801_checked box27686_6_gram802_checked

def box27686_6_gram798 : Tree 12 := .split 6 0xa05140313270507343717031 1 7 (-75657216299185) box27686_6_gram799 box27686_6_gram800
private theorem box27686_6_gram798_checked : box27686_6_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram790_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram798_run box27686_6_gram798_left_eq box27686_6_gram798_right_eq box27686_6_gram799_checked box27686_6_gram800_checked

def box27686_6_gram790 : Tree 12 := .split 3 0x923061a575a1 3 7 (72239506832321) box27686_6_gram791 box27686_6_gram798
private theorem box27686_6_gram790_checked : box27686_6_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram782_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram790_run box27686_6_gram790_left_eq box27686_6_gram790_right_eq box27686_6_gram791_checked box27686_6_gram798_checked

def box27686_6_gram782 : Tree 12 := .split 6 0x4351a9419541a47154717031 1 10 (134486167441727) box27686_6_gram783 box27686_6_gram790
private theorem box27686_6_gram782_checked : box27686_6_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram774_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram782_run box27686_6_gram782_left_eq box27686_6_gram782_right_eq box27686_6_gram783_checked box27686_6_gram790_checked

def box27686_6_gram774 : Tree 12 := .split 0 0x0 1 7 (-87423006527693) box27686_6_gram775 box27686_6_gram782
theorem box27686_6_gram774_checked : box27686_6_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram773_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram774_run box27686_6_gram774_left_eq box27686_6_gram774_right_eq box27686_6_gram775_checked box27686_6_gram782_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

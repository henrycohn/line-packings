module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box05.Bounds

/-! # Gram checks for row 21110 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_5_gram18_run : box21110_5_gram4_right.bind (run row21110Orientation.signs 0 0x0) = box21110_5_gram4_right :=
  run_from_zero row21110Orientation.signs 0 box21110_5_gram4_right

private def box21110_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram4_right 0 0 1 2 (80429427483155) false).map Grid.toRows)
private def box21110_5_gram18_left : Option (Grid 12) := box21110_5_gram18_leftRows.map Grid.ofRows
private theorem box21110_5_gram18_left_eq : splitChild? row21110Orientation.signs box21110_5_gram4_right 0 0 1 2 (80429427483155) false = box21110_5_gram18_left := by decide +kernel

private def box21110_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram4_right 0 0 1 2 (80429427483155) true).map Grid.toRows)
private def box21110_5_gram18_right : Option (Grid 12) := box21110_5_gram18_rightRows.map Grid.ofRows
private theorem box21110_5_gram18_right_eq : splitChild? row21110Orientation.signs box21110_5_gram4_right 0 0 1 2 (80429427483155) true = box21110_5_gram18_right := by decide +kernel

private def box21110_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram18_left.bind (run row21110Orientation.signs 4 0x9253215353213210))).map Grid.toRows)
private def box21110_5_gram19_run0 : Option (Grid 12) := box21110_5_gram19_run0Rows.map Grid.ofRows
private theorem box21110_5_gram19_run0_eq : (box21110_5_gram18_left.bind (run row21110Orientation.signs 4 0x9253215353213210)) = box21110_5_gram19_run0 := by decide +kernel

private theorem box21110_5_gram19_run : box21110_5_gram18_left.bind (run row21110Orientation.signs 4 0x9253215353213210) = box21110_5_gram19_run0 :=
  box21110_5_gram19_run0_eq

private def box21110_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram19_run0 0 0 0 7 (186058090232797) false).map Grid.toRows)
private def box21110_5_gram19_left : Option (Grid 12) := box21110_5_gram19_leftRows.map Grid.ofRows
private theorem box21110_5_gram19_left_eq : splitChild? row21110Orientation.signs box21110_5_gram19_run0 0 0 0 7 (186058090232797) false = box21110_5_gram19_left := by decide +kernel

private def box21110_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram19_run0 0 0 0 7 (186058090232797) true).map Grid.toRows)
private def box21110_5_gram19_right : Option (Grid 12) := box21110_5_gram19_rightRows.map Grid.ofRows
private theorem box21110_5_gram19_right_eq : splitChild? row21110Orientation.signs box21110_5_gram19_run0 0 0 0 7 (186058090232797) true = box21110_5_gram19_right := by decide +kernel

private theorem box21110_5_gram20_run : box21110_5_gram19_left.bind (run row21110Orientation.signs 0 0x0) = box21110_5_gram19_left :=
  run_from_zero row21110Orientation.signs 0 box21110_5_gram19_left

private def box21110_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram19_left 0 0 1 2 (64924828166664) false).map Grid.toRows)
private def box21110_5_gram20_left : Option (Grid 12) := box21110_5_gram20_leftRows.map Grid.ofRows
private theorem box21110_5_gram20_left_eq : splitChild? row21110Orientation.signs box21110_5_gram19_left 0 0 1 2 (64924828166664) false = box21110_5_gram20_left := by decide +kernel

private def box21110_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram19_left 0 0 1 2 (64924828166664) true).map Grid.toRows)
private def box21110_5_gram20_right : Option (Grid 12) := box21110_5_gram20_rightRows.map Grid.ofRows
private theorem box21110_5_gram20_right_eq : splitChild? row21110Orientation.signs box21110_5_gram19_left 0 0 1 2 (64924828166664) true = box21110_5_gram20_right := by decide +kernel

private def box21110_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram20_left.bind (run row21110Orientation.signs 5 0x50212150502121303251))).map Grid.toRows)
private def box21110_5_gram21_run0 : Option (Grid 12) := box21110_5_gram21_run0Rows.map Grid.ofRows
private theorem box21110_5_gram21_run0_eq : (box21110_5_gram20_left.bind (run row21110Orientation.signs 5 0x50212150502121303251)) = box21110_5_gram21_run0 := by decide +kernel

private theorem box21110_5_gram21_run : box21110_5_gram20_left.bind (run row21110Orientation.signs 5 0x50212150502121303251) = box21110_5_gram21_run0 :=
  box21110_5_gram21_run0_eq

def box21110_5_gram21 : Tree 12 := .close 5 0x50212150502121303251
private theorem box21110_5_gram21_checked : box21110_5_gram21.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box21110_5_gram21_run (by decide +kernel)

private def box21110_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram20_right.bind (run row21110Orientation.signs 32 0x907660529640907665437621964063406140907660529640907665439640634060526543a0517621a154a054a4515410908798328032827153215021712042103210))).map Grid.toRows)
private def box21110_5_gram22_run0 : Option (Grid 12) := box21110_5_gram22_run0Rows.map Grid.ofRows
private theorem box21110_5_gram22_run0_eq : (box21110_5_gram20_right.bind (run row21110Orientation.signs 32 0x907660529640907665437621964063406140907660529640907665439640634060526543a0517621a154a054a4515410908798328032827153215021712042103210)) = box21110_5_gram22_run0 := by decide +kernel

private def box21110_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram22_run0.bind (run row21110Orientation.signs 1 0x9076))).map Grid.toRows)
private def box21110_5_gram22_run32 : Option (Grid 12) := box21110_5_gram22_run32Rows.map Grid.ofRows
private theorem box21110_5_gram22_run32_eq : (box21110_5_gram22_run0.bind (run row21110Orientation.signs 1 0x9076)) = box21110_5_gram22_run32 := by decide +kernel

private theorem box21110_5_gram22_run : box21110_5_gram20_right.bind (run row21110Orientation.signs 33 0x907660529640907665437621964063406140907660529640907665439640634060526543a0517621a154a054a4515410908798328032827153215021712042103210) = box21110_5_gram22_run32 :=
  run_from_eq row21110Orientation.signs 32 1 0x907660529640907665437621964063406140907660529640907665439640634060526543a0517621a154a054a4515410908798328032827153215021712042103210 box21110_5_gram22_run0_eq (box21110_5_gram22_run32_eq)

private def box21110_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram22_run32 0 0 0 7 (176084886059141) false).map Grid.toRows)
private def box21110_5_gram22_left : Option (Grid 12) := box21110_5_gram22_leftRows.map Grid.ofRows
private theorem box21110_5_gram22_left_eq : splitChild? row21110Orientation.signs box21110_5_gram22_run32 0 0 0 7 (176084886059141) false = box21110_5_gram22_left := by decide +kernel

private def box21110_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram22_run32 0 0 0 7 (176084886059141) true).map Grid.toRows)
private def box21110_5_gram22_right : Option (Grid 12) := box21110_5_gram22_rightRows.map Grid.ofRows
private theorem box21110_5_gram22_right_eq : splitChild? row21110Orientation.signs box21110_5_gram22_run32 0 0 0 7 (176084886059141) true = box21110_5_gram22_right := by decide +kernel

private def box21110_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram22_left.bind (run row21110Orientation.signs 32 0x8462826186baa6b8a8b6a8548453a690a490a640964086ba907685a4a854a054a690a490a64096409076a0546052a49096409076a054a49096409076964090768453654385328671827176219640634061407120))).map Grid.toRows)
private def box21110_5_gram23_run0 : Option (Grid 12) := box21110_5_gram23_run0Rows.map Grid.ofRows
private theorem box21110_5_gram23_run0_eq : (box21110_5_gram22_left.bind (run row21110Orientation.signs 32 0x8462826186baa6b8a8b6a8548453a690a490a640964086ba907685a4a854a054a690a490a64096409076a0546052a49096409076a054a49096409076964090768453654385328671827176219640634061407120)) = box21110_5_gram23_run0 := by decide +kernel

private def box21110_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram23_run0.bind (run row21110Orientation.signs 10 0x8462826186baa6b8a8b6a8548453a690a490a640))).map Grid.toRows)
private def box21110_5_gram23_run32 : Option (Grid 12) := box21110_5_gram23_run32Rows.map Grid.ofRows
private theorem box21110_5_gram23_run32_eq : (box21110_5_gram23_run0.bind (run row21110Orientation.signs 10 0x8462826186baa6b8a8b6a8548453a690a490a640)) = box21110_5_gram23_run32 := by decide +kernel

private theorem box21110_5_gram23_run : box21110_5_gram22_left.bind (run row21110Orientation.signs 42 0x8462826186baa6b8a8b6a8548453a690a490a640964086ba907685a4a854a054a690a490a64096409076a0546052a49096409076a054a49096409076964090768453654385328671827176219640634061407120) = box21110_5_gram23_run32 :=
  run_from_eq row21110Orientation.signs 32 10 0x8462826186baa6b8a8b6a8548453a690a490a640964086ba907685a4a854a054a690a490a64096409076a0546052a49096409076a054a49096409076964090768453654385328671827176219640634061407120 box21110_5_gram23_run0_eq (box21110_5_gram23_run32_eq)

def box21110_5_gram23 : Tree 12 := .close 42 0x8462826186baa6b8a8b6a8548453a690a490a640964086ba907685a4a854a054a690a490a64096409076a0546052a49096409076a054a49096409076964090768453654385328671827176219640634061407120
private theorem box21110_5_gram23_checked : box21110_5_gram23.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box21110_5_gram23_run (by decide +kernel)

private def box21110_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram22_right.bind (run row21110Orientation.signs 9 0x813282719076813282717621964061407120))).map Grid.toRows)
private def box21110_5_gram24_run0 : Option (Grid 12) := box21110_5_gram24_run0Rows.map Grid.ofRows
private theorem box21110_5_gram24_run0_eq : (box21110_5_gram22_right.bind (run row21110Orientation.signs 9 0x813282719076813282717621964061407120)) = box21110_5_gram24_run0 := by decide +kernel

private theorem box21110_5_gram24_run : box21110_5_gram22_right.bind (run row21110Orientation.signs 9 0x813282719076813282717621964061407120) = box21110_5_gram24_run0 :=
  box21110_5_gram24_run0_eq

private def box21110_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram24_run0 0 0 1 2 (72677127824909) false).map Grid.toRows)
private def box21110_5_gram24_left : Option (Grid 12) := box21110_5_gram24_leftRows.map Grid.ofRows
private theorem box21110_5_gram24_left_eq : splitChild? row21110Orientation.signs box21110_5_gram24_run0 0 0 1 2 (72677127824909) false = box21110_5_gram24_left := by decide +kernel

private def box21110_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram24_run0 0 0 1 2 (72677127824909) true).map Grid.toRows)
private def box21110_5_gram24_right : Option (Grid 12) := box21110_5_gram24_rightRows.map Grid.ofRows
private theorem box21110_5_gram24_right_eq : splitChild? row21110Orientation.signs box21110_5_gram24_run0 0 0 1 2 (72677127824909) true = box21110_5_gram24_right := by decide +kernel

private def box21110_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram24_left.bind (run row21110Orientation.signs 32 0xb0a4b084b064a054b4a0a490b460a460a6b89076b084b064a854a0546052a49096405410b4869076a054845365436352605265428532803286718271a45154314231762153215021964071203210))).map Grid.toRows)
private def box21110_5_gram25_run0 : Option (Grid 12) := box21110_5_gram25_run0Rows.map Grid.ofRows
private theorem box21110_5_gram25_run0_eq : (box21110_5_gram24_left.bind (run row21110Orientation.signs 32 0xb0a4b084b064a054b4a0a490b460a460a6b89076b084b064a854a0546052a49096405410b4869076a054845365436352605265428532803286718271a45154314231762153215021964071203210)) = box21110_5_gram25_run0 := by decide +kernel

private def box21110_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram25_run0.bind (run row21110Orientation.signs 7 0xb0a4b084b064a054b4a0a490b460))).map Grid.toRows)
private def box21110_5_gram25_run32 : Option (Grid 12) := box21110_5_gram25_run32Rows.map Grid.ofRows
private theorem box21110_5_gram25_run32_eq : (box21110_5_gram25_run0.bind (run row21110Orientation.signs 7 0xb0a4b084b064a054b4a0a490b460)) = box21110_5_gram25_run32 := by decide +kernel

private theorem box21110_5_gram25_run : box21110_5_gram24_left.bind (run row21110Orientation.signs 39 0xb0a4b084b064a054b4a0a490b460a460a6b89076b084b064a854a0546052a49096405410b4869076a054845365436352605265428532803286718271a45154314231762153215021964071203210) = box21110_5_gram25_run32 :=
  run_from_eq row21110Orientation.signs 32 7 0xb0a4b084b064a054b4a0a490b460a460a6b89076b084b064a854a0546052a49096405410b4869076a054845365436352605265428532803286718271a45154314231762153215021964071203210 box21110_5_gram25_run0_eq (box21110_5_gram25_run32_eq)

def box21110_5_gram25 : Tree 12 := .close 39 0xb0a4b084b064a054b4a0a490b460a460a6b89076b084b064a854a0546052a49096405410b4869076a054845365436352605265428532803286718271a45154314231762153215021964071203210
private theorem box21110_5_gram25_checked : box21110_5_gram25.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box21110_5_gram25_run (by decide +kernel)

private def box21110_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram24_right.bind (run row21110Orientation.signs 32 0xa096a6b5b5a4a054a490b46096409076b584b084b064a054853284328032827176216521a490964061405410b4869076605265428432813286718271a0514231762150219640712042103210))).map Grid.toRows)
private def box21110_5_gram26_run0 : Option (Grid 12) := box21110_5_gram26_run0Rows.map Grid.ofRows
private theorem box21110_5_gram26_run0_eq : (box21110_5_gram24_right.bind (run row21110Orientation.signs 32 0xa096a6b5b5a4a054a490b46096409076b584b084b064a054853284328032827176216521a490964061405410b4869076605265428432813286718271a0514231762150219640712042103210)) = box21110_5_gram26_run0 := by decide +kernel

private def box21110_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram26_run0.bind (run row21110Orientation.signs 6 0xa096a6b5b5a4a054a490b460))).map Grid.toRows)
private def box21110_5_gram26_run32 : Option (Grid 12) := box21110_5_gram26_run32Rows.map Grid.ofRows
private theorem box21110_5_gram26_run32_eq : (box21110_5_gram26_run0.bind (run row21110Orientation.signs 6 0xa096a6b5b5a4a054a490b460)) = box21110_5_gram26_run32 := by decide +kernel

private theorem box21110_5_gram26_run : box21110_5_gram24_right.bind (run row21110Orientation.signs 38 0xa096a6b5b5a4a054a490b46096409076b584b084b064a054853284328032827176216521a490964061405410b4869076605265428432813286718271a0514231762150219640712042103210) = box21110_5_gram26_run32 :=
  run_from_eq row21110Orientation.signs 32 6 0xa096a6b5b5a4a054a490b46096409076b584b084b064a054853284328032827176216521a490964061405410b4869076605265428432813286718271a0514231762150219640712042103210 box21110_5_gram26_run0_eq (box21110_5_gram26_run32_eq)

def box21110_5_gram26 : Tree 12 := .close 38 0xa096a6b5b5a4a054a490b46096409076b584b084b064a054853284328032827176216521a490964061405410b4869076605265428432813286718271a0514231762150219640712042103210
private theorem box21110_5_gram26_checked : box21110_5_gram26.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box21110_5_gram26_run (by decide +kernel)

def box21110_5_gram24 : Tree 12 := .split 9 0x813282719076813282717621964061407120 1 2 (72677127824909) box21110_5_gram25 box21110_5_gram26
private theorem box21110_5_gram24_checked : box21110_5_gram24.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box21110_5_gram24_run box21110_5_gram24_left_eq box21110_5_gram24_right_eq box21110_5_gram25_checked box21110_5_gram26_checked

def box21110_5_gram22 : Tree 12 := .split 33 0x907660529640907665437621964063406140907660529640907665439640634060526543a0517621a154a054a4515410908798328032827153215021712042103210 0 7 (176084886059141) box21110_5_gram23 box21110_5_gram24
private theorem box21110_5_gram22_checked : box21110_5_gram22.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box21110_5_gram22_run box21110_5_gram22_left_eq box21110_5_gram22_right_eq box21110_5_gram23_checked box21110_5_gram24_checked

def box21110_5_gram20 : Tree 12 := .split 0 0x0 1 2 (64924828166664) box21110_5_gram21 box21110_5_gram22
private theorem box21110_5_gram20_checked : box21110_5_gram20.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box21110_5_gram20_run box21110_5_gram20_left_eq box21110_5_gram20_right_eq box21110_5_gram21_checked box21110_5_gram22_checked

private def box21110_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram19_right.bind (run row21110Orientation.signs 1 0x6140))).map Grid.toRows)
private def box21110_5_gram27_run0 : Option (Grid 12) := box21110_5_gram27_run0Rows.map Grid.ofRows
private theorem box21110_5_gram27_run0_eq : (box21110_5_gram19_right.bind (run row21110Orientation.signs 1 0x6140)) = box21110_5_gram27_run0 := by decide +kernel

private theorem box21110_5_gram27_run : box21110_5_gram19_right.bind (run row21110Orientation.signs 1 0x6140) = box21110_5_gram27_run0 :=
  box21110_5_gram27_run0_eq

private def box21110_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram27_run0 0 0 1 2 (64924828166664) false).map Grid.toRows)
private def box21110_5_gram27_left : Option (Grid 12) := box21110_5_gram27_leftRows.map Grid.ofRows
private theorem box21110_5_gram27_left_eq : splitChild? row21110Orientation.signs box21110_5_gram27_run0 0 0 1 2 (64924828166664) false = box21110_5_gram27_left := by decide +kernel

private def box21110_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram27_run0 0 0 1 2 (64924828166664) true).map Grid.toRows)
private def box21110_5_gram27_right : Option (Grid 12) := box21110_5_gram27_rightRows.map Grid.ofRows
private theorem box21110_5_gram27_right_eq : splitChild? row21110Orientation.signs box21110_5_gram27_run0 0 0 1 2 (64924828166664) true = box21110_5_gram27_right := by decide +kernel

private def box21110_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram27_left.bind (run row21110Orientation.signs 32 0x40b6b485b065b584b0848453805365438043635260526542853282715431423153215021213071203210b486845321536543715285328132b0328671827132515431762153217120))).map Grid.toRows)
private def box21110_5_gram28_run0 : Option (Grid 12) := box21110_5_gram28_run0Rows.map Grid.ofRows
private theorem box21110_5_gram28_run0_eq : (box21110_5_gram27_left.bind (run row21110Orientation.signs 32 0x40b6b485b065b584b0848453805365438043635260526542853282715431423153215021213071203210b486845321536543715285328132b0328671827132515431762153217120)) = box21110_5_gram28_run0 := by decide +kernel

private def box21110_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram28_run0.bind (run row21110Orientation.signs 4 0x40b6b485b065b584))).map Grid.toRows)
private def box21110_5_gram28_run32 : Option (Grid 12) := box21110_5_gram28_run32Rows.map Grid.ofRows
private theorem box21110_5_gram28_run32_eq : (box21110_5_gram28_run0.bind (run row21110Orientation.signs 4 0x40b6b485b065b584)) = box21110_5_gram28_run32 := by decide +kernel

private theorem box21110_5_gram28_run : box21110_5_gram27_left.bind (run row21110Orientation.signs 36 0x40b6b485b065b584b0848453805365438043635260526542853282715431423153215021213071203210b486845321536543715285328132b0328671827132515431762153217120) = box21110_5_gram28_run32 :=
  run_from_eq row21110Orientation.signs 32 4 0x40b6b485b065b584b0848453805365438043635260526542853282715431423153215021213071203210b486845321536543715285328132b0328671827132515431762153217120 box21110_5_gram28_run0_eq (box21110_5_gram28_run32_eq)

def box21110_5_gram28 : Tree 12 := .close 36 0x40b6b485b065b584b0848453805365438043635260526542853282715431423153215021213071203210b486845321536543715285328132b0328671827132515431762153217120
private theorem box21110_5_gram28_checked : box21110_5_gram28.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box21110_5_gram28_run (by decide +kernel)

private def box21110_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram27_right.bind (run row21110Orientation.signs 24 0x6052813282716543813282716340605281326543a1548271a45154107532813282714231732153215021712042103210))).map Grid.toRows)
private def box21110_5_gram29_run0 : Option (Grid 12) := box21110_5_gram29_run0Rows.map Grid.ofRows
private theorem box21110_5_gram29_run0_eq : (box21110_5_gram27_right.bind (run row21110Orientation.signs 24 0x6052813282716543813282716340605281326543a1548271a45154107532813282714231732153215021712042103210)) = box21110_5_gram29_run0 := by decide +kernel

private theorem box21110_5_gram29_run : box21110_5_gram27_right.bind (run row21110Orientation.signs 24 0x6052813282716543813282716340605281326543a1548271a45154107532813282714231732153215021712042103210) = box21110_5_gram29_run0 :=
  box21110_5_gram29_run0_eq

private def box21110_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram29_run0 0 0 0 7 (196031294406453) false).map Grid.toRows)
private def box21110_5_gram29_left : Option (Grid 12) := box21110_5_gram29_leftRows.map Grid.ofRows
private theorem box21110_5_gram29_left_eq : splitChild? row21110Orientation.signs box21110_5_gram29_run0 0 0 0 7 (196031294406453) false = box21110_5_gram29_left := by decide +kernel

private def box21110_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram29_run0 0 0 0 7 (196031294406453) true).map Grid.toRows)
private def box21110_5_gram29_right : Option (Grid 12) := box21110_5_gram29_rightRows.map Grid.ofRows
private theorem box21110_5_gram29_right_eq : splitChild? row21110Orientation.signs box21110_5_gram29_run0 0 0 0 7 (196031294406453) true = box21110_5_gram29_right := by decide +kernel

private def box21110_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram29_left.bind (run row21110Orientation.signs 32 0xb096b9a5b58490548453b4609640954095ba9087b9a5987585b4b584b084985490548453b960b460964095ba907685b4b084b054b960b460b084b054b460964095409076b584b084b46096409076b084b46096409076b084b083b375b5848032b781827180219640b4869076b1a5b175b58485328432813286718271b761762196406140b4866052843281328671827190876543983281328032827176217321634061407120))).map Grid.toRows)
private def box21110_5_gram30_run0 : Option (Grid 12) := box21110_5_gram30_run0Rows.map Grid.ofRows
private theorem box21110_5_gram30_run0_eq : (box21110_5_gram29_left.bind (run row21110Orientation.signs 32 0xb096b9a5b58490548453b4609640954095ba9087b9a5987585b4b584b084985490548453b960b460964095ba907685b4b084b054b960b460b084b054b460964095409076b584b084b46096409076b084b46096409076b084b083b375b5848032b781827180219640b4869076b1a5b175b58485328432813286718271b761762196406140b4866052843281328671827190876543983281328032827176217321634061407120)) = box21110_5_gram30_run0 := by decide +kernel

private def box21110_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram30_run0.bind (run row21110Orientation.signs 32 0xb096b9a5b58490548453b4609640954095ba9087b9a5987585b4b584b084985490548453b960b460964095ba907685b4b084b054b960b460b084b054b460964095409076b584b084b46096409076b084b46096409076b084b083b375b5848032b78182718021))).map Grid.toRows)
private def box21110_5_gram30_run32 : Option (Grid 12) := box21110_5_gram30_run32Rows.map Grid.ofRows
private theorem box21110_5_gram30_run32_eq : (box21110_5_gram30_run0.bind (run row21110Orientation.signs 32 0xb096b9a5b58490548453b4609640954095ba9087b9a5987585b4b584b084985490548453b960b460964095ba907685b4b084b054b960b460b084b054b460964095409076b584b084b46096409076b084b46096409076b084b083b375b5848032b78182718021)) = box21110_5_gram30_run32 := by decide +kernel

private def box21110_5_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram30_run32.bind (run row21110Orientation.signs 19 0xb096b9a5b58490548453b4609640954095ba9087b9a5987585b4b584b084985490548453b960))).map Grid.toRows)
private def box21110_5_gram30_run64 : Option (Grid 12) := box21110_5_gram30_run64Rows.map Grid.ofRows
private theorem box21110_5_gram30_run64_eq : (box21110_5_gram30_run32.bind (run row21110Orientation.signs 19 0xb096b9a5b58490548453b4609640954095ba9087b9a5987585b4b584b084985490548453b960)) = box21110_5_gram30_run64 := by decide +kernel

private theorem box21110_5_gram30_run : box21110_5_gram29_left.bind (run row21110Orientation.signs 83 0xb096b9a5b58490548453b4609640954095ba9087b9a5987585b4b584b084985490548453b960b460964095ba907685b4b084b054b960b460b084b054b460964095409076b584b084b46096409076b084b46096409076b084b083b375b5848032b781827180219640b4869076b1a5b175b58485328432813286718271b761762196406140b4866052843281328671827190876543983281328032827176217321634061407120) = box21110_5_gram30_run64 :=
  run_from_eq row21110Orientation.signs 32 51 0xb096b9a5b58490548453b4609640954095ba9087b9a5987585b4b584b084985490548453b960b460964095ba907685b4b084b054b960b460b084b054b460964095409076b584b084b46096409076b084b46096409076b084b083b375b5848032b781827180219640b4869076b1a5b175b58485328432813286718271b761762196406140b4866052843281328671827190876543983281328032827176217321634061407120 box21110_5_gram30_run0_eq (run_from_eq row21110Orientation.signs 32 19 0xb096b9a5b58490548453b4609640954095ba9087b9a5987585b4b584b084985490548453b960b460964095ba907685b4b084b054b960b460b084b054b460964095409076b584b084b46096409076b084b46096409076b084b083b375b5848032b78182718021 box21110_5_gram30_run32_eq (box21110_5_gram30_run64_eq))

def box21110_5_gram30 : Tree 12 := .close 83 0xb096b9a5b58490548453b4609640954095ba9087b9a5987585b4b584b084985490548453b960b460964095ba907685b4b084b054b960b460b084b054b460964095409076b584b084b46096409076b084b46096409076b084b083b375b5848032b781827180219640b4869076b1a5b175b58485328432813286718271b761762196406140b4866052843281328671827190876543983281328032827176217321634061407120
private theorem box21110_5_gram30_checked : box21110_5_gram30.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box21110_5_gram30_run (by decide +kernel)

private def box21110_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram29_right.bind (run row21110Orientation.signs 32 0xb25353b2b382b35282b1b281b5718271b261b386b176b17586b176b1b7816140b176b17560528132b7818271b175b5846543853284328132b7818271b761762163406140b486b1a5b175b584605285328432813286718271b48665437532843281328671827176217321634061407120))).map Grid.toRows)
private def box21110_5_gram31_run0 : Option (Grid 12) := box21110_5_gram31_run0Rows.map Grid.ofRows
private theorem box21110_5_gram31_run0_eq : (box21110_5_gram29_right.bind (run row21110Orientation.signs 32 0xb25353b2b382b35282b1b281b5718271b261b386b176b17586b176b1b7816140b176b17560528132b7818271b175b5846543853284328132b7818271b761762163406140b486b1a5b175b584605285328432813286718271b48665437532843281328671827176217321634061407120)) = box21110_5_gram31_run0 := by decide +kernel

private def box21110_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram31_run0.bind (run row21110Orientation.signs 24 0xb25353b2b382b35282b1b281b5718271b261b386b176b17586b176b1b7816140b176b17560528132b7818271b175b584))).map Grid.toRows)
private def box21110_5_gram31_run32 : Option (Grid 12) := box21110_5_gram31_run32Rows.map Grid.ofRows
private theorem box21110_5_gram31_run32_eq : (box21110_5_gram31_run0.bind (run row21110Orientation.signs 24 0xb25353b2b382b35282b1b281b5718271b261b386b176b17586b176b1b7816140b176b17560528132b7818271b175b584)) = box21110_5_gram31_run32 := by decide +kernel

private theorem box21110_5_gram31_run : box21110_5_gram29_right.bind (run row21110Orientation.signs 56 0xb25353b2b382b35282b1b281b5718271b261b386b176b17586b176b1b7816140b176b17560528132b7818271b175b5846543853284328132b7818271b761762163406140b486b1a5b175b584605285328432813286718271b48665437532843281328671827176217321634061407120) = box21110_5_gram31_run32 :=
  run_from_eq row21110Orientation.signs 32 24 0xb25353b2b382b35282b1b281b5718271b261b386b176b17586b176b1b7816140b176b17560528132b7818271b175b5846543853284328132b7818271b761762163406140b486b1a5b175b584605285328432813286718271b48665437532843281328671827176217321634061407120 box21110_5_gram31_run0_eq (box21110_5_gram31_run32_eq)

def box21110_5_gram31 : Tree 12 := .close 56 0xb25353b2b382b35282b1b281b5718271b261b386b176b17586b176b1b7816140b176b17560528132b7818271b175b5846543853284328132b7818271b761762163406140b486b1a5b175b584605285328432813286718271b48665437532843281328671827176217321634061407120
private theorem box21110_5_gram31_checked : box21110_5_gram31.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box21110_5_gram31_run (by decide +kernel)

def box21110_5_gram29 : Tree 12 := .split 24 0x6052813282716543813282716340605281326543a1548271a45154107532813282714231732153215021712042103210 0 7 (196031294406453) box21110_5_gram30 box21110_5_gram31
private theorem box21110_5_gram29_checked : box21110_5_gram29.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box21110_5_gram29_run box21110_5_gram29_left_eq box21110_5_gram29_right_eq box21110_5_gram30_checked box21110_5_gram31_checked

def box21110_5_gram27 : Tree 12 := .split 1 0x6140 1 2 (64924828166664) box21110_5_gram28 box21110_5_gram29
private theorem box21110_5_gram27_checked : box21110_5_gram27.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box21110_5_gram27_run box21110_5_gram27_left_eq box21110_5_gram27_right_eq box21110_5_gram28_checked box21110_5_gram29_checked

def box21110_5_gram19 : Tree 12 := .split 4 0x9253215353213210 0 7 (186058090232797) box21110_5_gram20 box21110_5_gram27
private theorem box21110_5_gram19_checked : box21110_5_gram19.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box21110_5_gram19_run box21110_5_gram19_left_eq box21110_5_gram19_right_eq box21110_5_gram20_checked box21110_5_gram27_checked

private def box21110_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram18_right.bind (run row21110Orientation.signs 18 0x843021305410321084638671762180215021213071203210803282718231213071203210))).map Grid.toRows)
private def box21110_5_gram32_run0 : Option (Grid 12) := box21110_5_gram32_run0Rows.map Grid.ofRows
private theorem box21110_5_gram32_run0_eq : (box21110_5_gram18_right.bind (run row21110Orientation.signs 18 0x843021305410321084638671762180215021213071203210803282718231213071203210)) = box21110_5_gram32_run0 := by decide +kernel

private theorem box21110_5_gram32_run : box21110_5_gram18_right.bind (run row21110Orientation.signs 18 0x843021305410321084638671762180215021213071203210803282718231213071203210) = box21110_5_gram32_run0 :=
  box21110_5_gram32_run0_eq

private def box21110_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram32_run0 0 0 0 7 (186058090232797) false).map Grid.toRows)
private def box21110_5_gram32_left : Option (Grid 12) := box21110_5_gram32_leftRows.map Grid.ofRows
private theorem box21110_5_gram32_left_eq : splitChild? row21110Orientation.signs box21110_5_gram32_run0 0 0 0 7 (186058090232797) false = box21110_5_gram32_left := by decide +kernel

private def box21110_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram32_run0 0 0 0 7 (186058090232797) true).map Grid.toRows)
private def box21110_5_gram32_right : Option (Grid 12) := box21110_5_gram32_rightRows.map Grid.ofRows
private theorem box21110_5_gram32_right_eq : splitChild? row21110Orientation.signs box21110_5_gram32_run0 0 0 0 7 (186058090232797) true = box21110_5_gram32_right := by decide +kernel

private def box21110_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram32_left.bind (run row21110Orientation.signs 2 0x65437320))).map Grid.toRows)
private def box21110_5_gram33_run0 : Option (Grid 12) := box21110_5_gram33_run0Rows.map Grid.ofRows
private theorem box21110_5_gram33_run0_eq : (box21110_5_gram32_left.bind (run row21110Orientation.signs 2 0x65437320)) = box21110_5_gram33_run0 := by decide +kernel

private theorem box21110_5_gram33_run : box21110_5_gram32_left.bind (run row21110Orientation.signs 2 0x65437320) = box21110_5_gram33_run0 :=
  box21110_5_gram33_run0_eq

private def box21110_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram33_run0 0 0 1 2 (90662951699968) false).map Grid.toRows)
private def box21110_5_gram33_left : Option (Grid 12) := box21110_5_gram33_leftRows.map Grid.ofRows
private theorem box21110_5_gram33_left_eq : splitChild? row21110Orientation.signs box21110_5_gram33_run0 0 0 1 2 (90662951699968) false = box21110_5_gram33_left := by decide +kernel

private def box21110_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram33_run0 0 0 1 2 (90662951699968) true).map Grid.toRows)
private def box21110_5_gram33_right : Option (Grid 12) := box21110_5_gram33_rightRows.map Grid.ofRows
private theorem box21110_5_gram33_right_eq : splitChild? row21110Orientation.signs box21110_5_gram33_run0 0 0 1 2 (90662951699968) true = box21110_5_gram33_right := by decide +kernel

private def box21110_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram33_left.bind (run row21110Orientation.signs 32 0x9076a154a0546543964063409076a495605296409540907665437621964063406140907660529640907665438132827196406340605265438132827176216340614060526543904295326340541092736052654281328271423165217321532150219240712042103210))).map Grid.toRows)
private def box21110_5_gram34_run0 : Option (Grid 12) := box21110_5_gram34_run0Rows.map Grid.ofRows
private theorem box21110_5_gram34_run0_eq : (box21110_5_gram33_left.bind (run row21110Orientation.signs 32 0x9076a154a0546543964063409076a495605296409540907665437621964063406140907660529640907665438132827196406340605265438132827176216340614060526543904295326340541092736052654281328271423165217321532150219240712042103210)) = box21110_5_gram34_run0 := by decide +kernel

private def box21110_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram34_run0.bind (run row21110Orientation.signs 21 0x9076a154a0546543964063409076a4956052964095409076654376219640634061409076605296409076))).map Grid.toRows)
private def box21110_5_gram34_run32 : Option (Grid 12) := box21110_5_gram34_run32Rows.map Grid.ofRows
private theorem box21110_5_gram34_run32_eq : (box21110_5_gram34_run0.bind (run row21110Orientation.signs 21 0x9076a154a0546543964063409076a4956052964095409076654376219640634061409076605296409076)) = box21110_5_gram34_run32 := by decide +kernel

private theorem box21110_5_gram34_run : box21110_5_gram33_left.bind (run row21110Orientation.signs 53 0x9076a154a0546543964063409076a495605296409540907665437621964063406140907660529640907665438132827196406340605265438132827176216340614060526543904295326340541092736052654281328271423165217321532150219240712042103210) = box21110_5_gram34_run32 :=
  run_from_eq row21110Orientation.signs 32 21 0x9076a154a0546543964063409076a495605296409540907665437621964063406140907660529640907665438132827196406340605265438132827176216340614060526543904295326340541092736052654281328271423165217321532150219240712042103210 box21110_5_gram34_run0_eq (box21110_5_gram34_run32_eq)

private def box21110_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram34_run32 0 0 0 7 (176084886059141) false).map Grid.toRows)
private def box21110_5_gram34_left : Option (Grid 12) := box21110_5_gram34_leftRows.map Grid.ofRows
private theorem box21110_5_gram34_left_eq : splitChild? row21110Orientation.signs box21110_5_gram34_run32 0 0 0 7 (176084886059141) false = box21110_5_gram34_left := by decide +kernel

private def box21110_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram34_run32 0 0 0 7 (176084886059141) true).map Grid.toRows)
private def box21110_5_gram34_right : Option (Grid 12) := box21110_5_gram34_rightRows.map Grid.ofRows
private theorem box21110_5_gram34_right_eq : splitChild? row21110Orientation.signs box21110_5_gram34_run32 0 0 0 7 (176084886059141) true = box21110_5_gram34_right := by decide +kernel

private def box21110_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram34_left.bind (run row21110Orientation.signs 32 0xb486b4a5a48585a4b583b3a2846285328261a49086baa6b8a8b6b2a6a854a354a254a0548532843286718271a690a490a35096408640a2409076a0548432813280328271a4909640907681328271a05176217120))).map Grid.toRows)
private def box21110_5_gram35_run0 : Option (Grid 12) := box21110_5_gram35_run0Rows.map Grid.ofRows
private theorem box21110_5_gram35_run0_eq : (box21110_5_gram34_left.bind (run row21110Orientation.signs 32 0xb486b4a5a48585a4b583b3a2846285328261a49086baa6b8a8b6b2a6a854a354a254a0548532843286718271a690a490a35096408640a2409076a0548432813280328271a4909640907681328271a05176217120)) = box21110_5_gram35_run0 := by decide +kernel

private def box21110_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram35_run0.bind (run row21110Orientation.signs 10 0xb486b4a5a48585a4b583b3a2846285328261a490))).map Grid.toRows)
private def box21110_5_gram35_run32 : Option (Grid 12) := box21110_5_gram35_run32Rows.map Grid.ofRows
private theorem box21110_5_gram35_run32_eq : (box21110_5_gram35_run0.bind (run row21110Orientation.signs 10 0xb486b4a5a48585a4b583b3a2846285328261a490)) = box21110_5_gram35_run32 := by decide +kernel

private theorem box21110_5_gram35_run : box21110_5_gram34_left.bind (run row21110Orientation.signs 42 0xb486b4a5a48585a4b583b3a2846285328261a49086baa6b8a8b6b2a6a854a354a254a0548532843286718271a690a490a35096408640a2409076a0548432813280328271a4909640907681328271a05176217120) = box21110_5_gram35_run32 :=
  run_from_eq row21110Orientation.signs 32 10 0xb486b4a5a48585a4b583b3a2846285328261a49086baa6b8a8b6b2a6a854a354a254a0548532843286718271a690a490a35096408640a2409076a0548432813280328271a4909640907681328271a05176217120 box21110_5_gram35_run0_eq (box21110_5_gram35_run32_eq)

def box21110_5_gram35 : Tree 12 := .close 42 0xb486b4a5a48585a4b583b3a2846285328261a49086baa6b8a8b6b2a6a854a354a254a0548532843286718271a690a490a35096408640a2409076a0548432813280328271a4909640907681328271a05176217120
private theorem box21110_5_gram35_checked : box21110_5_gram35.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box21110_5_gram35_run (by decide +kernel)

private def box21110_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram34_right.bind (run row21110Orientation.signs 32 0x86baa6b8a8b6a8548532843286718271a690a4909640a6b89076a854a054853284328132867182717621a490964061409076605281328271a0517621964061407120))).map Grid.toRows)
private def box21110_5_gram36_run0 : Option (Grid 12) := box21110_5_gram36_run0Rows.map Grid.ofRows
private theorem box21110_5_gram36_run0_eq : (box21110_5_gram34_right.bind (run row21110Orientation.signs 32 0x86baa6b8a8b6a8548532843286718271a690a4909640a6b89076a854a054853284328132867182717621a490964061409076605281328271a0517621964061407120)) = box21110_5_gram36_run0 := by decide +kernel

private def box21110_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram36_run0.bind (run row21110Orientation.signs 1 0x86ba))).map Grid.toRows)
private def box21110_5_gram36_run32 : Option (Grid 12) := box21110_5_gram36_run32Rows.map Grid.ofRows
private theorem box21110_5_gram36_run32_eq : (box21110_5_gram36_run0.bind (run row21110Orientation.signs 1 0x86ba)) = box21110_5_gram36_run32 := by decide +kernel

private theorem box21110_5_gram36_run : box21110_5_gram34_right.bind (run row21110Orientation.signs 33 0x86baa6b8a8b6a8548532843286718271a690a4909640a6b89076a854a054853284328132867182717621a490964061409076605281328271a0517621964061407120) = box21110_5_gram36_run32 :=
  run_from_eq row21110Orientation.signs 32 1 0x86baa6b8a8b6a8548532843286718271a690a4909640a6b89076a854a054853284328132867182717621a490964061409076605281328271a0517621964061407120 box21110_5_gram36_run0_eq (box21110_5_gram36_run32_eq)

def box21110_5_gram36 : Tree 12 := .close 33 0x86baa6b8a8b6a8548532843286718271a690a4909640a6b89076a854a054853284328132867182717621a490964061409076605281328271a0517621964061407120
private theorem box21110_5_gram36_checked : box21110_5_gram36.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box21110_5_gram36_run (by decide +kernel)

def box21110_5_gram34 : Tree 12 := .split 53 0x9076a154a0546543964063409076a495605296409540907665437621964063406140907660529640907665438132827196406340605265438132827176216340614060526543904295326340541092736052654281328271423165217321532150219240712042103210 0 7 (176084886059141) box21110_5_gram35 box21110_5_gram36
private theorem box21110_5_gram34_checked : box21110_5_gram34.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box21110_5_gram34_run box21110_5_gram34_left_eq box21110_5_gram34_right_eq box21110_5_gram35_checked box21110_5_gram36_checked

private def box21110_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram33_right.bind (run row21110Orientation.signs 32 0xa0b6b084b054a0548453605285328271652153218021a690a490b460964061409076b584b084b064a0546052762165215021964061402130712054103210b486a49560529042953285328432803286718271a051423176216521532150218640614021307120541042103210a15492736052654284328132827165217321802150212130712042103210))).map Grid.toRows)
private def box21110_5_gram37_run0 : Option (Grid 12) := box21110_5_gram37_run0Rows.map Grid.ofRows
private theorem box21110_5_gram37_run0_eq : (box21110_5_gram33_right.bind (run row21110Orientation.signs 32 0xa0b6b084b054a0548453605285328271652153218021a690a490b460964061409076b584b084b064a0546052762165215021964061402130712054103210b486a49560529042953285328432803286718271a051423176216521532150218640614021307120541042103210a15492736052654284328132827165217321802150212130712042103210)) = box21110_5_gram37_run0 := by decide +kernel

private def box21110_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram37_run0.bind (run row21110Orientation.signs 32 0xa0b6b084b054a0548453605285328271652153218021a690a490b460964061409076b584b084b064a0546052762165215021964061402130712054103210b486a4956052904295328532))).map Grid.toRows)
private def box21110_5_gram37_run32 : Option (Grid 12) := box21110_5_gram37_run32Rows.map Grid.ofRows
private theorem box21110_5_gram37_run32_eq : (box21110_5_gram37_run0.bind (run row21110Orientation.signs 32 0xa0b6b084b054a0548453605285328271652153218021a690a490b460964061409076b584b084b064a0546052762165215021964061402130712054103210b486a4956052904295328532)) = box21110_5_gram37_run32 := by decide +kernel

private def box21110_5_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram37_run32.bind (run row21110Orientation.signs 5 0xa0b6b084b054a0548453))).map Grid.toRows)
private def box21110_5_gram37_run64 : Option (Grid 12) := box21110_5_gram37_run64Rows.map Grid.ofRows
private theorem box21110_5_gram37_run64_eq : (box21110_5_gram37_run32.bind (run row21110Orientation.signs 5 0xa0b6b084b054a0548453)) = box21110_5_gram37_run64 := by decide +kernel

private theorem box21110_5_gram37_run : box21110_5_gram33_right.bind (run row21110Orientation.signs 69 0xa0b6b084b054a0548453605285328271652153218021a690a490b460964061409076b584b084b064a0546052762165215021964061402130712054103210b486a49560529042953285328432803286718271a051423176216521532150218640614021307120541042103210a15492736052654284328132827165217321802150212130712042103210) = box21110_5_gram37_run64 :=
  run_from_eq row21110Orientation.signs 32 37 0xa0b6b084b054a0548453605285328271652153218021a690a490b460964061409076b584b084b064a0546052762165215021964061402130712054103210b486a49560529042953285328432803286718271a051423176216521532150218640614021307120541042103210a15492736052654284328132827165217321802150212130712042103210 box21110_5_gram37_run0_eq (run_from_eq row21110Orientation.signs 32 5 0xa0b6b084b054a0548453605285328271652153218021a690a490b460964061409076b584b084b064a0546052762165215021964061402130712054103210b486a4956052904295328532 box21110_5_gram37_run32_eq (box21110_5_gram37_run64_eq))

def box21110_5_gram37 : Tree 12 := .close 69 0xa0b6b084b054a0548453605285328271652153218021a690a490b460964061409076b584b084b064a0546052762165215021964061402130712054103210b486a49560529042953285328432803286718271a051423176216521532150218640614021307120541042103210a15492736052654284328132827165217321802150212130712042103210
private theorem box21110_5_gram37_checked : box21110_5_gram37.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box21110_5_gram37_run (by decide +kernel)

def box21110_5_gram33 : Tree 12 := .split 2 0x65437320 1 2 (90662951699968) box21110_5_gram34 box21110_5_gram37
private theorem box21110_5_gram33_checked : box21110_5_gram33.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box21110_5_gram33_run box21110_5_gram33_left_eq box21110_5_gram33_right_eq box21110_5_gram34_checked box21110_5_gram37_checked

private def box21110_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram32_right.bind (run row21110Orientation.signs 2 0x65437320))).map Grid.toRows)
private def box21110_5_gram38_run0 : Option (Grid 12) := box21110_5_gram38_run0Rows.map Grid.ofRows
private theorem box21110_5_gram38_run0_eq : (box21110_5_gram32_right.bind (run row21110Orientation.signs 2 0x65437320)) = box21110_5_gram38_run0 := by decide +kernel

private theorem box21110_5_gram38_run : box21110_5_gram32_right.bind (run row21110Orientation.signs 2 0x65437320) = box21110_5_gram38_run0 :=
  box21110_5_gram38_run0_eq

private def box21110_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram38_run0 0 0 1 2 (90662951699968) false).map Grid.toRows)
private def box21110_5_gram38_left : Option (Grid 12) := box21110_5_gram38_leftRows.map Grid.ofRows
private theorem box21110_5_gram38_left_eq : splitChild? row21110Orientation.signs box21110_5_gram38_run0 0 0 1 2 (90662951699968) false = box21110_5_gram38_left := by decide +kernel

private def box21110_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_5_gram38_run0 0 0 1 2 (90662951699968) true).map Grid.toRows)
private def box21110_5_gram38_right : Option (Grid 12) := box21110_5_gram38_rightRows.map Grid.ofRows
private theorem box21110_5_gram38_right_eq : splitChild? row21110Orientation.signs box21110_5_gram38_run0 0 0 1 2 (90662951699968) true = box21110_5_gram38_right := by decide +kernel

private def box21110_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram38_left.bind (run row21110Orientation.signs 32 0x954095ba9087b9a5987580b4b5849854b05484538532b960b4609640954095ba907685b4b584b084b054b960b46096409076b084b0548432803282717621b460964061409076b584b084b0646052853284328132803282717621802196406140b4869076654360528432813286718271762196406340614090766543605281328271964063409076654360528132827176219640634061405410908765438043635260526542983284328132803282714231652153215021712042103210))).map Grid.toRows)
private def box21110_5_gram39_run0 : Option (Grid 12) := box21110_5_gram39_run0Rows.map Grid.ofRows
private theorem box21110_5_gram39_run0_eq : (box21110_5_gram38_left.bind (run row21110Orientation.signs 32 0x954095ba9087b9a5987580b4b5849854b05484538532b960b4609640954095ba907685b4b584b084b054b960b46096409076b084b0548432803282717621b460964061409076b584b084b0646052853284328132803282717621802196406140b4869076654360528432813286718271762196406340614090766543605281328271964063409076654360528132827176219640634061405410908765438043635260526542983284328132803282714231652153215021712042103210)) = box21110_5_gram39_run0 := by decide +kernel

private def box21110_5_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram39_run0.bind (run row21110Orientation.signs 32 0x954095ba9087b9a5987580b4b5849854b05484538532b960b4609640954095ba907685b4b584b084b054b960b46096409076b084b0548432803282717621b460964061409076b584b084b0646052853284328132803282717621802196406140b48690766543605284328132867182717621964063406140907665436052))).map Grid.toRows)
private def box21110_5_gram39_run32 : Option (Grid 12) := box21110_5_gram39_run32Rows.map Grid.ofRows
private theorem box21110_5_gram39_run32_eq : (box21110_5_gram39_run0.bind (run row21110Orientation.signs 32 0x954095ba9087b9a5987580b4b5849854b05484538532b960b4609640954095ba907685b4b584b084b054b960b46096409076b084b0548432803282717621b460964061409076b584b084b0646052853284328132803282717621802196406140b48690766543605284328132867182717621964063406140907665436052)) = box21110_5_gram39_run32 := by decide +kernel

private def box21110_5_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram39_run32.bind (run row21110Orientation.signs 31 0x954095ba9087b9a5987580b4b5849854b05484538532b960b4609640954095ba907685b4b584b084b054b960b46096409076b084b0548432803282717621))).map Grid.toRows)
private def box21110_5_gram39_run64 : Option (Grid 12) := box21110_5_gram39_run64Rows.map Grid.ofRows
private theorem box21110_5_gram39_run64_eq : (box21110_5_gram39_run32.bind (run row21110Orientation.signs 31 0x954095ba9087b9a5987580b4b5849854b05484538532b960b4609640954095ba907685b4b584b084b054b960b46096409076b084b0548432803282717621)) = box21110_5_gram39_run64 := by decide +kernel

private theorem box21110_5_gram39_run : box21110_5_gram38_left.bind (run row21110Orientation.signs 95 0x954095ba9087b9a5987580b4b5849854b05484538532b960b4609640954095ba907685b4b584b084b054b960b46096409076b084b0548432803282717621b460964061409076b584b084b0646052853284328132803282717621802196406140b4869076654360528432813286718271762196406340614090766543605281328271964063409076654360528132827176219640634061405410908765438043635260526542983284328132803282714231652153215021712042103210) = box21110_5_gram39_run64 :=
  run_from_eq row21110Orientation.signs 32 63 0x954095ba9087b9a5987580b4b5849854b05484538532b960b4609640954095ba907685b4b584b084b054b960b46096409076b084b0548432803282717621b460964061409076b584b084b0646052853284328132803282717621802196406140b4869076654360528432813286718271762196406340614090766543605281328271964063409076654360528132827176219640634061405410908765438043635260526542983284328132803282714231652153215021712042103210 box21110_5_gram39_run0_eq (run_from_eq row21110Orientation.signs 32 31 0x954095ba9087b9a5987580b4b5849854b05484538532b960b4609640954095ba907685b4b584b084b054b960b46096409076b084b0548432803282717621b460964061409076b584b084b0646052853284328132803282717621802196406140b48690766543605284328132867182717621964063406140907665436052 box21110_5_gram39_run32_eq (box21110_5_gram39_run64_eq))

def box21110_5_gram39 : Tree 12 := .close 95 0x954095ba9087b9a5987580b4b5849854b05484538532b960b4609640954095ba907685b4b584b084b054b960b46096409076b084b0548432803282717621b460964061409076b584b084b0646052853284328132803282717621802196406140b4869076654360528432813286718271762196406340614090766543605281328271964063409076654360528132827176219640634061405410908765438043635260526542983284328132803282714231652153215021712042103210
private theorem box21110_5_gram39_checked : box21110_5_gram39.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box21110_5_gram39_run (by decide +kernel)

private def box21110_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram38_right.bind (run row21110Orientation.signs 32 0x7594745395bab9a5b58495328532753273215321b960b460964074207120541042109076b084b0649273605284328032827190414231762165217321802150219640614032109087b486605298328432913281328032867182717621652161402130712032109273925360526542813282714231652173215021213071203210))).map Grid.toRows)
private def box21110_5_gram40_run0 : Option (Grid 12) := box21110_5_gram40_run0Rows.map Grid.ofRows
private theorem box21110_5_gram40_run0_eq : (box21110_5_gram38_right.bind (run row21110Orientation.signs 32 0x7594745395bab9a5b58495328532753273215321b960b460964074207120541042109076b084b0649273605284328032827190414231762165217321802150219640614032109087b486605298328432913281328032867182717621652161402130712032109273925360526542813282714231652173215021213071203210)) = box21110_5_gram40_run0 := by decide +kernel

private def box21110_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_5_gram40_run0.bind (run row21110Orientation.signs 32 0x7594745395bab9a5b58495328532753273215321b960b460964074207120541042109076b084b064927360528432803282719041423176216521732180215021))).map Grid.toRows)
private def box21110_5_gram40_run32 : Option (Grid 12) := box21110_5_gram40_run32Rows.map Grid.ofRows
private theorem box21110_5_gram40_run32_eq : (box21110_5_gram40_run0.bind (run row21110Orientation.signs 32 0x7594745395bab9a5b58495328532753273215321b960b460964074207120541042109076b084b064927360528432803282719041423176216521732180215021)) = box21110_5_gram40_run32 := by decide +kernel

private theorem box21110_5_gram40_run : box21110_5_gram38_right.bind (run row21110Orientation.signs 64 0x7594745395bab9a5b58495328532753273215321b960b460964074207120541042109076b084b0649273605284328032827190414231762165217321802150219640614032109087b486605298328432913281328032867182717621652161402130712032109273925360526542813282714231652173215021213071203210) = box21110_5_gram40_run32 :=
  run_from_eq row21110Orientation.signs 32 32 0x7594745395bab9a5b58495328532753273215321b960b460964074207120541042109076b084b0649273605284328032827190414231762165217321802150219640614032109087b486605298328432913281328032867182717621652161402130712032109273925360526542813282714231652173215021213071203210 box21110_5_gram40_run0_eq (box21110_5_gram40_run32_eq)

def box21110_5_gram40 : Tree 12 := .close 64 0x7594745395bab9a5b58495328532753273215321b960b460964074207120541042109076b084b0649273605284328032827190414231762165217321802150219640614032109087b486605298328432913281328032867182717621652161402130712032109273925360526542813282714231652173215021213071203210
private theorem box21110_5_gram40_checked : box21110_5_gram40.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box21110_5_gram40_run (by decide +kernel)

def box21110_5_gram38 : Tree 12 := .split 2 0x65437320 1 2 (90662951699968) box21110_5_gram39 box21110_5_gram40
private theorem box21110_5_gram38_checked : box21110_5_gram38.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box21110_5_gram38_run box21110_5_gram38_left_eq box21110_5_gram38_right_eq box21110_5_gram39_checked box21110_5_gram40_checked

def box21110_5_gram32 : Tree 12 := .split 18 0x843021305410321084638671762180215021213071203210803282718231213071203210 0 7 (186058090232797) box21110_5_gram33 box21110_5_gram38
private theorem box21110_5_gram32_checked : box21110_5_gram32.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box21110_5_gram32_run box21110_5_gram32_left_eq box21110_5_gram32_right_eq box21110_5_gram33_checked box21110_5_gram38_checked

def box21110_5_gram18 : Tree 12 := .split 0 0x0 1 2 (80429427483155) box21110_5_gram19 box21110_5_gram32
theorem box21110_5_gram18_checked : box21110_5_gram18.checkToFrom row21110Orientation.signs (fun _ => false) box21110_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_5_gram18_run box21110_5_gram18_left_eq box21110_5_gram18_right_eq box21110_5_gram19_checked box21110_5_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

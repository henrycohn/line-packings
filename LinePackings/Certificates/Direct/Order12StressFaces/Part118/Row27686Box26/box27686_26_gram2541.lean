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
private def box27686_26_gram2541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2540_left.bind (run row27686Orientation.signs 22 0x6021502121303210703252a1a271213032108273213032102130321082302130a2739173a371327197318731))).map Grid.toRows)
private def box27686_26_gram2541_run0 : Option (Grid 12) := box27686_26_gram2541_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2541_run0_eq : (box27686_26_gram2540_left.bind (run row27686Orientation.signs 22 0x6021502121303210703252a1a271213032108273213032102130321082302130a2739173a371327197318731)) = box27686_26_gram2541_run0 := by decide +kernel

private theorem box27686_26_gram2541_run : box27686_26_gram2540_left.bind (run row27686Orientation.signs 22 0x6021502121303210703252a1a271213032108273213032102130321082302130a2739173a371327197318731) = box27686_26_gram2541_run0 :=
  box27686_26_gram2541_run0_eq

private def box27686_26_gram2541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2541_run0 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram2541_left : Option (Grid 12) := box27686_26_gram2541_leftRows.map Grid.ofRows
private theorem box27686_26_gram2541_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2541_run0 0 0 1 10 (95592158019744) false = box27686_26_gram2541_left := by decide +kernel

private def box27686_26_gram2541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2541_run0 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram2541_right : Option (Grid 12) := box27686_26_gram2541_rightRows.map Grid.ofRows
private theorem box27686_26_gram2541_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2541_run0 0 0 1 10 (95592158019744) true = box27686_26_gram2541_right := by decide +kernel

private def box27686_26_gram2542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2541_left.bind (run row27686Orientation.signs 31 0x409884a7a4878073984387a1738143814081a47184714371873170318490983084a781a771838173807387a187317031732171a881a787a282a1a471a271))).map Grid.toRows)
private def box27686_26_gram2542_run0 : Option (Grid 12) := box27686_26_gram2542_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2542_run0_eq : (box27686_26_gram2541_left.bind (run row27686Orientation.signs 31 0x409884a7a4878073984387a1738143814081a47184714371873170318490983084a781a771838173807387a187317031732171a881a787a282a1a471a271)) = box27686_26_gram2542_run0 := by decide +kernel

private theorem box27686_26_gram2542_run : box27686_26_gram2541_left.bind (run row27686Orientation.signs 31 0x409884a7a4878073984387a1738143814081a47184714371873170318490983084a781a771838173807387a187317031732171a881a787a282a1a471a271) = box27686_26_gram2542_run0 :=
  box27686_26_gram2542_run0_eq

def box27686_26_gram2542 : Tree 12 := .close 31 0x409884a7a4878073984387a1738143814081a47184714371873170318490983084a781a771838173807387a187317031732171a881a787a282a1a471a271
private theorem box27686_26_gram2542_checked : box27686_26_gram2542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2541_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2542_run (by decide +kernel)

private def box27686_26_gram2543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2541_right.bind (run row27686Orientation.signs 31 0x43a761a5a4515431a62143a761a5a451a62161a55431a62161a5a62143a761a5a4515431a62143a761a55471a941a621a321613275a1a471a271a0516320))).map Grid.toRows)
private def box27686_26_gram2543_run0 : Option (Grid 12) := box27686_26_gram2543_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2543_run0_eq : (box27686_26_gram2541_right.bind (run row27686Orientation.signs 31 0x43a761a5a4515431a62143a761a5a451a62161a55431a62161a5a62143a761a5a4515431a62143a761a55471a941a621a321613275a1a471a271a0516320)) = box27686_26_gram2543_run0 := by decide +kernel

private theorem box27686_26_gram2543_run : box27686_26_gram2541_right.bind (run row27686Orientation.signs 31 0x43a761a5a4515431a62143a761a5a451a62161a55431a62161a5a62143a761a5a4515431a62143a761a55471a941a621a321613275a1a471a271a0516320) = box27686_26_gram2543_run0 :=
  box27686_26_gram2543_run0_eq

private def box27686_26_gram2543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2543_run0 0 0 3 7 (131927722833549) false).map Grid.toRows)
private def box27686_26_gram2543_left : Option (Grid 12) := box27686_26_gram2543_leftRows.map Grid.ofRows
private theorem box27686_26_gram2543_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2543_run0 0 0 3 7 (131927722833549) false = box27686_26_gram2543_left := by decide +kernel

private def box27686_26_gram2543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2543_run0 0 0 3 7 (131927722833549) true).map Grid.toRows)
private def box27686_26_gram2543_right : Option (Grid 12) := box27686_26_gram2543_rightRows.map Grid.ofRows
private theorem box27686_26_gram2543_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2543_run0 0 0 3 7 (131927722833549) true = box27686_26_gram2543_right := by decide +kernel

private def box27686_26_gram2544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2543_left.bind (run row27686Orientation.signs 32 0x90a898b6807387a296718261862186b996b898b661a59671a6218621762198a0a980a940983061a5807387a282a140515031a62182a061a5a0738073534154317031a621))).map Grid.toRows)
private def box27686_26_gram2544_run0 : Option (Grid 12) := box27686_26_gram2544_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2544_run0_eq : (box27686_26_gram2543_left.bind (run row27686Orientation.signs 32 0x90a898b6807387a296718261862186b996b898b661a59671a6218621762198a0a980a940983061a5807387a282a140515031a62182a061a5a0738073534154317031a621)) = box27686_26_gram2544_run0 := by decide +kernel

private def box27686_26_gram2544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2544_run0.bind (run row27686Orientation.signs 2 0x90a898b6))).map Grid.toRows)
private def box27686_26_gram2544_run32 : Option (Grid 12) := box27686_26_gram2544_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2544_run32_eq : (box27686_26_gram2544_run0.bind (run row27686Orientation.signs 2 0x90a898b6)) = box27686_26_gram2544_run32 := by decide +kernel

private theorem box27686_26_gram2544_run : box27686_26_gram2543_left.bind (run row27686Orientation.signs 34 0x90a898b6807387a296718261862186b996b898b661a59671a6218621762198a0a980a940983061a5807387a282a140515031a62182a061a5a0738073534154317031a621) = box27686_26_gram2544_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x90a898b6807387a296718261862186b996b898b661a59671a6218621762198a0a980a940983061a5807387a282a140515031a62182a061a5a0738073534154317031a621 box27686_26_gram2544_run0_eq (box27686_26_gram2544_run32_eq)

def box27686_26_gram2544 : Tree 12 := .close 34 0x90a898b6807387a296718261862186b996b898b661a59671a6218621762198a0a980a940983061a5807387a282a140515031a62182a061a5a0738073534154317031a621
private theorem box27686_26_gram2544_checked : box27686_26_gram2544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2543_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2544_run (by decide +kernel)

private def box27686_26_gram2545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2543_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_26_gram2545_run0 : Option (Grid 12) := box27686_26_gram2545_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2545_run0_eq : (box27686_26_gram2543_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_26_gram2545_run0 := by decide +kernel

private theorem box27686_26_gram2545_run : box27686_26_gram2543_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_26_gram2545_run0 :=
  box27686_26_gram2545_run0_eq

def box27686_26_gram2545 : Tree 12 := .close 2 0xa1757531
private theorem box27686_26_gram2545_checked : box27686_26_gram2545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2543_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2545_run (by decide +kernel)

def box27686_26_gram2543 : Tree 12 := .split 31 0x43a761a5a4515431a62143a761a5a451a62161a55431a62161a5a62143a761a5a4515431a62143a761a55471a941a621a321613275a1a471a271a0516320 3 7 (131927722833549) box27686_26_gram2544 box27686_26_gram2545
private theorem box27686_26_gram2543_checked : box27686_26_gram2543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2541_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2543_run box27686_26_gram2543_left_eq box27686_26_gram2543_right_eq box27686_26_gram2544_checked box27686_26_gram2545_checked

def box27686_26_gram2541 : Tree 12 := .split 22 0x6021502121303210703252a1a271213032108273213032102130321082302130a2739173a371327197318731 1 10 (95592158019744) box27686_26_gram2542 box27686_26_gram2543
theorem box27686_26_gram2541_checked : box27686_26_gram2541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2540_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2541_run box27686_26_gram2541_left_eq box27686_26_gram2541_right_eq box27686_26_gram2542_checked box27686_26_gram2543_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

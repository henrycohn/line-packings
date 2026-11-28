module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram575_left.bind (run row27686Orientation.signs 20 0x21303210217371327032547121303210217321303210217363722130321021732130321021732130))).map Grid.toRows)
private def box27686_0_gram576_run0 : Option (Grid 12) := box27686_0_gram576_run0Rows.map Grid.ofRows
private theorem box27686_0_gram576_run0_eq : (box27686_0_gram575_left.bind (run row27686Orientation.signs 20 0x21303210217371327032547121303210217321303210217363722130321021732130321021732130)) = box27686_0_gram576_run0 := by decide +kernel

private theorem box27686_0_gram576_run : box27686_0_gram575_left.bind (run row27686Orientation.signs 20 0x21303210217371327032547121303210217321303210217363722130321021732130321021732130) = box27686_0_gram576_run0 :=
  box27686_0_gram576_run0_eq

private def box27686_0_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram576_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram576_left : Option (Grid 12) := box27686_0_gram576_leftRows.map Grid.ofRows
private theorem box27686_0_gram576_left_eq : splitChild? row27686Orientation.signs box27686_0_gram576_run0 0 0 1 10 (132586579960203) false = box27686_0_gram576_left := by decide +kernel

private def box27686_0_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram576_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram576_right : Option (Grid 12) := box27686_0_gram576_rightRows.map Grid.ofRows
private theorem box27686_0_gram576_right_eq : splitChild? row27686Orientation.signs box27686_0_gram576_run0 0 0 1 10 (132586579960203) true = box27686_0_gram576_right := by decide +kernel

private def box27686_0_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram576_left.bind (run row27686Orientation.signs 11 0x61a587a3a62161a5a62143a7a273765375a1a471a371))).map Grid.toRows)
private def box27686_0_gram577_run0 : Option (Grid 12) := box27686_0_gram577_run0Rows.map Grid.ofRows
private theorem box27686_0_gram577_run0_eq : (box27686_0_gram576_left.bind (run row27686Orientation.signs 11 0x61a587a3a62161a5a62143a7a273765375a1a471a371)) = box27686_0_gram577_run0 := by decide +kernel

private theorem box27686_0_gram577_run : box27686_0_gram576_left.bind (run row27686Orientation.signs 11 0x61a587a3a62161a5a62143a7a273765375a1a471a371) = box27686_0_gram577_run0 :=
  box27686_0_gram577_run0_eq

private def box27686_0_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram577_run0 0 0 1 7 (-43748021303955) false).map Grid.toRows)
private def box27686_0_gram577_left : Option (Grid 12) := box27686_0_gram577_leftRows.map Grid.ofRows
private theorem box27686_0_gram577_left_eq : splitChild? row27686Orientation.signs box27686_0_gram577_run0 0 0 1 7 (-43748021303955) false = box27686_0_gram577_left := by decide +kernel

private def box27686_0_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram577_run0 0 0 1 7 (-43748021303955) true).map Grid.toRows)
private def box27686_0_gram577_right : Option (Grid 12) := box27686_0_gram577_rightRows.map Grid.ofRows
private theorem box27686_0_gram577_right_eq : splitChild? row27686Orientation.signs box27686_0_gram577_run0 0 0 1 7 (-43748021303955) true = box27686_0_gram577_right := by decide +kernel

private def box27686_0_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram577_left.bind (run row27686Orientation.signs 32 0xa965a974957497a395a3a693a493a9839683a653a38254718261a940984063b8b39884a798b66375617587a375a380a38493a2738173a07380739853a3828732967186718261a02197409540914098b686a561a595748573a273827387a1967154715371a051a9419741a341973150314031a621502161a587a3a2735273914375a1a671a471a3715371437170317621))).map Grid.toRows)
private def box27686_0_gram578_run0 : Option (Grid 12) := box27686_0_gram578_run0Rows.map Grid.ofRows
private theorem box27686_0_gram578_run0_eq : (box27686_0_gram577_left.bind (run row27686Orientation.signs 32 0xa965a974957497a395a3a693a493a9839683a653a38254718261a940984063b8b39884a798b66375617587a375a380a38493a2738173a07380739853a3828732967186718261a02197409540914098b686a561a595748573a273827387a1967154715371a051a9419741a341973150314031a621502161a587a3a2735273914375a1a671a471a3715371437170317621)) = box27686_0_gram578_run0 := by decide +kernel

private def box27686_0_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram578_run0.bind (run row27686Orientation.signs 32 0xa965a974957497a395a3a693a493a9839683a653a38254718261a940984063b8b39884a798b66375617587a375a380a38493a2738173a07380739853a3828732967186718261a02197409540914098b6))).map Grid.toRows)
private def box27686_0_gram578_run32 : Option (Grid 12) := box27686_0_gram578_run32Rows.map Grid.ofRows
private theorem box27686_0_gram578_run32_eq : (box27686_0_gram578_run0.bind (run row27686Orientation.signs 32 0xa965a974957497a395a3a693a493a9839683a653a38254718261a940984063b8b39884a798b66375617587a375a380a38493a2738173a07380739853a3828732967186718261a02197409540914098b6)) = box27686_0_gram578_run32 := by decide +kernel

private def box27686_0_gram578_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram578_run32.bind (run row27686Orientation.signs 8 0xa965a974957497a395a3a693a493a983))).map Grid.toRows)
private def box27686_0_gram578_run64 : Option (Grid 12) := box27686_0_gram578_run64Rows.map Grid.ofRows
private theorem box27686_0_gram578_run64_eq : (box27686_0_gram578_run32.bind (run row27686Orientation.signs 8 0xa965a974957497a395a3a693a493a983)) = box27686_0_gram578_run64 := by decide +kernel

private theorem box27686_0_gram578_run : box27686_0_gram577_left.bind (run row27686Orientation.signs 72 0xa965a974957497a395a3a693a493a9839683a653a38254718261a940984063b8b39884a798b66375617587a375a380a38493a2738173a07380739853a3828732967186718261a02197409540914098b686a561a595748573a273827387a1967154715371a051a9419741a341973150314031a621502161a587a3a2735273914375a1a671a471a3715371437170317621) = box27686_0_gram578_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xa965a974957497a395a3a693a493a9839683a653a38254718261a940984063b8b39884a798b66375617587a375a380a38493a2738173a07380739853a3828732967186718261a02197409540914098b686a561a595748573a273827387a1967154715371a051a9419741a341973150314031a621502161a587a3a2735273914375a1a671a471a3715371437170317621 box27686_0_gram578_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xa965a974957497a395a3a693a493a9839683a653a38254718261a940984063b8b39884a798b66375617587a375a380a38493a2738173a07380739853a3828732967186718261a02197409540914098b6 box27686_0_gram578_run32_eq (box27686_0_gram578_run64_eq))

def box27686_0_gram578 : Tree 12 := .close 72 0xa965a974957497a395a3a693a493a9839683a653a38254718261a940984063b8b39884a798b66375617587a375a380a38493a2738173a07380739853a3828732967186718261a02197409540914098b686a561a595748573a273827387a1967154715371a051a9419741a341973150314031a621502161a587a3a2735273914375a1a671a471a3715371437170317621
private theorem box27686_0_gram578_checked : box27686_0_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram577_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram578_run (by decide +kernel)

private def box27686_0_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram577_right.bind (run row27686Orientation.signs 30 0x63b8b3a8ba8686a5637585a375a38573a382873287a1a67153718261a6217621a321732121307120321061a58273217387a175a1a671867170317621))).map Grid.toRows)
private def box27686_0_gram579_run0 : Option (Grid 12) := box27686_0_gram579_run0Rows.map Grid.ofRows
private theorem box27686_0_gram579_run0_eq : (box27686_0_gram577_right.bind (run row27686Orientation.signs 30 0x63b8b3a8ba8686a5637585a375a38573a382873287a1a67153718261a6217621a321732121307120321061a58273217387a175a1a671867170317621)) = box27686_0_gram579_run0 := by decide +kernel

private theorem box27686_0_gram579_run : box27686_0_gram577_right.bind (run row27686Orientation.signs 30 0x63b8b3a8ba8686a5637585a375a38573a382873287a1a67153718261a6217621a321732121307120321061a58273217387a175a1a671867170317621) = box27686_0_gram579_run0 :=
  box27686_0_gram579_run0_eq

def box27686_0_gram579 : Tree 12 := .close 30 0x63b8b3a8ba8686a5637585a375a38573a382873287a1a67153718261a6217621a321732121307120321061a58273217387a175a1a671867170317621
private theorem box27686_0_gram579_checked : box27686_0_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram577_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram579_run (by decide +kernel)

def box27686_0_gram577 : Tree 12 := .split 11 0x61a587a3a62161a5a62143a7a273765375a1a471a371 1 7 (-43748021303955) box27686_0_gram578 box27686_0_gram579
private theorem box27686_0_gram577_checked : box27686_0_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram576_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram577_run box27686_0_gram577_left_eq box27686_0_gram577_right_eq box27686_0_gram578_checked box27686_0_gram579_checked

private def box27686_0_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram576_right.bind (run row27686Orientation.signs 32 0x647575a392a3a3825471826161a575a3a2738273a3828261a621a94061a587a3a2738273a3824031a62187a3a2738273a3828261645143a761a587a3a2738273a3828261a051a621502161a587a3a2738273a3828261a62161a587a3a27382735273a382537182615031a62161a587a375a3a2738273a382a62187a3a273a953a38253718261954061a5a62186217621502161a58273527376a29541a62161a587a3a27375a154a182a1a471a37192303210))).map Grid.toRows)
private def box27686_0_gram580_run0 : Option (Grid 12) := box27686_0_gram580_run0Rows.map Grid.ofRows
private theorem box27686_0_gram580_run0_eq : (box27686_0_gram576_right.bind (run row27686Orientation.signs 32 0x647575a392a3a3825471826161a575a3a2738273a3828261a621a94061a587a3a2738273a3824031a62187a3a2738273a3828261645143a761a587a3a2738273a3828261a051a621502161a587a3a2738273a3828261a62161a587a3a27382735273a382537182615031a62161a587a375a3a2738273a382a62187a3a273a953a38253718261954061a5a62186217621502161a58273527376a29541a62161a587a3a27375a154a182a1a471a37192303210)) = box27686_0_gram580_run0 := by decide +kernel

private def box27686_0_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram580_run0.bind (run row27686Orientation.signs 32 0x647575a392a3a3825471826161a575a3a2738273a3828261a621a94061a587a3a2738273a3824031a62187a3a2738273a3828261645143a761a587a3a2738273a3828261a051a621502161a587a3a2738273a3828261a62161a587a3a27382735273a382537182615031a62161a587a375a3))).map Grid.toRows)
private def box27686_0_gram580_run32 : Option (Grid 12) := box27686_0_gram580_run32Rows.map Grid.ofRows
private theorem box27686_0_gram580_run32_eq : (box27686_0_gram580_run0.bind (run row27686Orientation.signs 32 0x647575a392a3a3825471826161a575a3a2738273a3828261a621a94061a587a3a2738273a3824031a62187a3a2738273a3828261645143a761a587a3a2738273a3828261a051a621502161a587a3a2738273a3828261a62161a587a3a27382735273a382537182615031a62161a587a375a3)) = box27686_0_gram580_run32 := by decide +kernel

private def box27686_0_gram580_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram580_run32.bind (run row27686Orientation.signs 25 0x647575a392a3a3825471826161a575a3a2738273a3828261a621a94061a587a3a2738273a3824031a62187a3a2738273a382))).map Grid.toRows)
private def box27686_0_gram580_run64 : Option (Grid 12) := box27686_0_gram580_run64Rows.map Grid.ofRows
private theorem box27686_0_gram580_run64_eq : (box27686_0_gram580_run32.bind (run row27686Orientation.signs 25 0x647575a392a3a3825471826161a575a3a2738273a3828261a621a94061a587a3a2738273a3824031a62187a3a2738273a382)) = box27686_0_gram580_run64 := by decide +kernel

private theorem box27686_0_gram580_run : box27686_0_gram576_right.bind (run row27686Orientation.signs 89 0x647575a392a3a3825471826161a575a3a2738273a3828261a621a94061a587a3a2738273a3824031a62187a3a2738273a3828261645143a761a587a3a2738273a3828261a051a621502161a587a3a2738273a3828261a62161a587a3a27382735273a382537182615031a62161a587a375a3a2738273a382a62187a3a273a953a38253718261954061a5a62186217621502161a58273527376a29541a62161a587a3a27375a154a182a1a471a37192303210) = box27686_0_gram580_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x647575a392a3a3825471826161a575a3a2738273a3828261a621a94061a587a3a2738273a3824031a62187a3a2738273a3828261645143a761a587a3a2738273a3828261a051a621502161a587a3a2738273a3828261a62161a587a3a27382735273a382537182615031a62161a587a375a3a2738273a382a62187a3a273a953a38253718261954061a5a62186217621502161a58273527376a29541a62161a587a3a27375a154a182a1a471a37192303210 box27686_0_gram580_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x647575a392a3a3825471826161a575a3a2738273a3828261a621a94061a587a3a2738273a3824031a62187a3a2738273a3828261645143a761a587a3a2738273a3828261a051a621502161a587a3a2738273a3828261a62161a587a3a27382735273a382537182615031a62161a587a375a3 box27686_0_gram580_run32_eq (box27686_0_gram580_run64_eq))

private def box27686_0_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram580_run64 0 0 1 7 (-43748021303955) false).map Grid.toRows)
private def box27686_0_gram580_left : Option (Grid 12) := box27686_0_gram580_leftRows.map Grid.ofRows
private theorem box27686_0_gram580_left_eq : splitChild? row27686Orientation.signs box27686_0_gram580_run64 0 0 1 7 (-43748021303955) false = box27686_0_gram580_left := by decide +kernel

private def box27686_0_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram580_run64 0 0 1 7 (-43748021303955) true).map Grid.toRows)
private def box27686_0_gram580_right : Option (Grid 12) := box27686_0_gram580_rightRows.map Grid.ofRows
private theorem box27686_0_gram580_right_eq : splitChild? row27686Orientation.signs box27686_0_gram580_run64 0 0 1 7 (-43748021303955) true = box27686_0_gram580_right := by decide +kernel

private def box27686_0_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram580_left.bind (run row27686Orientation.signs 32 0x769196719761974197317631916063b9b39898b660949143647140317621602198409640961084a743a761a58073914387328671a47164714371a62176216021))).map Grid.toRows)
private def box27686_0_gram581_run0 : Option (Grid 12) := box27686_0_gram581_run0Rows.map Grid.ofRows
private theorem box27686_0_gram581_run0_eq : (box27686_0_gram580_left.bind (run row27686Orientation.signs 32 0x769196719761974197317631916063b9b39898b660949143647140317621602198409640961084a743a761a58073914387328671a47164714371a62176216021)) = box27686_0_gram581_run0 := by decide +kernel

private theorem box27686_0_gram581_run : box27686_0_gram580_left.bind (run row27686Orientation.signs 32 0x769196719761974197317631916063b9b39898b660949143647140317621602198409640961084a743a761a58073914387328671a47164714371a62176216021) = box27686_0_gram581_run0 :=
  box27686_0_gram581_run0_eq

def box27686_0_gram581 : Tree 12 := .close 32 0x769196719761974197317631916063b9b39898b660949143647140317621602198409640961084a743a761a58073914387328671a47164714371a62176216021
private theorem box27686_0_gram581_checked : box27686_0_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram580_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram581_run (by decide +kernel)

private def box27686_0_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram580_right.bind (run row27686Orientation.signs 10 0x63b8b39898b6637575a396328671637153717621))).map Grid.toRows)
private def box27686_0_gram582_run0 : Option (Grid 12) := box27686_0_gram582_run0Rows.map Grid.ofRows
private theorem box27686_0_gram582_run0_eq : (box27686_0_gram580_right.bind (run row27686Orientation.signs 10 0x63b8b39898b6637575a396328671637153717621)) = box27686_0_gram582_run0 := by decide +kernel

private theorem box27686_0_gram582_run : box27686_0_gram580_right.bind (run row27686Orientation.signs 10 0x63b8b39898b6637575a396328671637153717621) = box27686_0_gram582_run0 :=
  box27686_0_gram582_run0_eq

def box27686_0_gram582 : Tree 12 := .close 10 0x63b8b39898b6637575a396328671637153717621
private theorem box27686_0_gram582_checked : box27686_0_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram580_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram582_run (by decide +kernel)

def box27686_0_gram580 : Tree 12 := .split 89 0x647575a392a3a3825471826161a575a3a2738273a3828261a621a94061a587a3a2738273a3824031a62187a3a2738273a3828261645143a761a587a3a2738273a3828261a051a621502161a587a3a2738273a3828261a62161a587a3a27382735273a382537182615031a62161a587a375a3a2738273a382a62187a3a273a953a38253718261954061a5a62186217621502161a58273527376a29541a62161a587a3a27375a154a182a1a471a37192303210 1 7 (-43748021303955) box27686_0_gram581 box27686_0_gram582
private theorem box27686_0_gram580_checked : box27686_0_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram576_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram580_run box27686_0_gram580_left_eq box27686_0_gram580_right_eq box27686_0_gram581_checked box27686_0_gram582_checked

def box27686_0_gram576 : Tree 12 := .split 20 0x21303210217371327032547121303210217321303210217363722130321021732130321021732130 1 10 (132586579960203) box27686_0_gram577 box27686_0_gram580
theorem box27686_0_gram576_checked : box27686_0_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram575_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram576_run box27686_0_gram576_left_eq box27686_0_gram576_right_eq box27686_0_gram577_checked box27686_0_gram580_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

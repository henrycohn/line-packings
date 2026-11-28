module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram3088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3066_right.bind (run row27686Orientation.signs 6 0xa2735073a371327175317031))).map Grid.toRows)
private def box27686_30_gram3088_run0 : Option (Grid 12) := box27686_30_gram3088_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3088_run0_eq : (box27686_30_gram3066_right.bind (run row27686Orientation.signs 6 0xa2735073a371327175317031)) = box27686_30_gram3088_run0 := by decide +kernel

private theorem box27686_30_gram3088_run : box27686_30_gram3066_right.bind (run row27686Orientation.signs 6 0xa2735073a371327175317031) = box27686_30_gram3088_run0 :=
  box27686_30_gram3088_run0_eq

private def box27686_30_gram3088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3088_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram3088_left : Option (Grid 12) := box27686_30_gram3088_leftRows.map Grid.ofRows
private theorem box27686_30_gram3088_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3088_run0 0 0 1 10 (130922616308685) false = box27686_30_gram3088_left := by decide +kernel

private def box27686_30_gram3088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3088_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram3088_right : Option (Grid 12) := box27686_30_gram3088_rightRows.map Grid.ofRows
private theorem box27686_30_gram3088_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3088_run0 0 0 1 10 (130922616308685) true = box27686_30_gram3088_right := by decide +kernel

private def box27686_30_gram3089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3088_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_30_gram3089_run0 : Option (Grid 12) := box27686_30_gram3089_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3089_run0_eq : (box27686_30_gram3088_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_30_gram3089_run0 := by decide +kernel

private theorem box27686_30_gram3089_run : box27686_30_gram3088_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_30_gram3089_run0 :=
  box27686_30_gram3089_run0_eq

private def box27686_30_gram3089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3089_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram3089_left : Option (Grid 12) := box27686_30_gram3089_leftRows.map Grid.ofRows
private theorem box27686_30_gram3089_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3089_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram3089_left := by decide +kernel

private def box27686_30_gram3089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3089_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram3089_right : Option (Grid 12) := box27686_30_gram3089_rightRows.map Grid.ofRows
private theorem box27686_30_gram3089_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3089_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram3089_right := by decide +kernel

private def box27686_30_gram3090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3089_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_30_gram3090_run0 : Option (Grid 12) := box27686_30_gram3090_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3090_run0_eq : (box27686_30_gram3089_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_30_gram3090_run0 := by decide +kernel

private theorem box27686_30_gram3090_run : box27686_30_gram3089_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_30_gram3090_run0 :=
  box27686_30_gram3090_run0_eq

def box27686_30_gram3090 : Tree 12 := .close 2 0x71a57531
private theorem box27686_30_gram3090_checked : box27686_30_gram3090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3089_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3090_run (by decide +kernel)

private def box27686_30_gram3091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3089_right.bind (run row27686Orientation.signs 32 0x86b996b898b698439671862184a082a086b996b896756175984380438621762184a082a061758043762184a0984061a59753765380439571a62184a06320849391438043615252a1a27152714031602198a084a0a9409540213080434351a0519541503184a032708493547153717051403198a0a94043a7a073807375a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram3091_run0 : Option (Grid 12) := box27686_30_gram3091_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3091_run0_eq : (box27686_30_gram3089_right.bind (run row27686Orientation.signs 32 0x86b996b898b698439671862184a082a086b996b896756175984380438621762184a082a061758043762184a0984061a59753765380439571a62184a06320849391438043615252a1a27152714031602198a084a0a9409540213080434351a0519541503184a032708493547153717051403198a0a94043a7a073807375a1a471a3717031)) = box27686_30_gram3091_run0 := by decide +kernel

private def box27686_30_gram3091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3091_run0.bind (run row27686Orientation.signs 32 0x86b996b898b698439671862184a082a086b996b896756175984380438621762184a082a061758043762184a0984061a59753765380439571a62184a06320849391438043))).map Grid.toRows)
private def box27686_30_gram3091_run32 : Option (Grid 12) := box27686_30_gram3091_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3091_run32_eq : (box27686_30_gram3091_run0.bind (run row27686Orientation.signs 32 0x86b996b898b698439671862184a082a086b996b896756175984380438621762184a082a061758043762184a0984061a59753765380439571a62184a06320849391438043)) = box27686_30_gram3091_run32 := by decide +kernel

private def box27686_30_gram3091_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3091_run32.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_30_gram3091_run64 : Option (Grid 12) := box27686_30_gram3091_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3091_run64_eq : (box27686_30_gram3091_run32.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_30_gram3091_run64 := by decide +kernel

private theorem box27686_30_gram3091_run : box27686_30_gram3089_right.bind (run row27686Orientation.signs 66 0x86b996b898b698439671862184a082a086b996b896756175984380438621762184a082a061758043762184a0984061a59753765380439571a62184a06320849391438043615252a1a27152714031602198a084a0a9409540213080434351a0519541503184a032708493547153717051403198a0a94043a7a073807375a1a471a3717031) = box27686_30_gram3091_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x86b996b898b698439671862184a082a086b996b896756175984380438621762184a082a061758043762184a0984061a59753765380439571a62184a06320849391438043615252a1a27152714031602198a084a0a9409540213080434351a0519541503184a032708493547153717051403198a0a94043a7a073807375a1a471a3717031 box27686_30_gram3091_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x86b996b898b698439671862184a082a086b996b896756175984380438621762184a082a061758043762184a0984061a59753765380439571a62184a06320849391438043 box27686_30_gram3091_run32_eq (box27686_30_gram3091_run64_eq))

def box27686_30_gram3091 : Tree 12 := .close 66 0x86b996b898b698439671862184a082a086b996b896756175984380438621762184a082a061758043762184a0984061a59753765380439571a62184a06320849391438043615252a1a27152714031602198a084a0a9409540213080434351a0519541503184a032708493547153717051403198a0a94043a7a073807375a1a471a3717031
private theorem box27686_30_gram3091_checked : box27686_30_gram3091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3089_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3091_run (by decide +kernel)

def box27686_30_gram3089 : Tree 12 := .split 1 0xa051 1 7 (-62734214503372) box27686_30_gram3090 box27686_30_gram3091
private theorem box27686_30_gram3089_checked : box27686_30_gram3089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3088_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3089_run box27686_30_gram3089_left_eq box27686_30_gram3089_right_eq box27686_30_gram3090_checked box27686_30_gram3091_checked

private def box27686_30_gram3092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3088_right.bind (run row27686Orientation.signs 7 0x60212130321021303210213075a1))).map Grid.toRows)
private def box27686_30_gram3092_run0 : Option (Grid 12) := box27686_30_gram3092_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3092_run0_eq : (box27686_30_gram3088_right.bind (run row27686Orientation.signs 7 0x60212130321021303210213075a1)) = box27686_30_gram3092_run0 := by decide +kernel

private theorem box27686_30_gram3092_run : box27686_30_gram3088_right.bind (run row27686Orientation.signs 7 0x60212130321021303210213075a1) = box27686_30_gram3092_run0 :=
  box27686_30_gram3092_run0_eq

private def box27686_30_gram3092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3092_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram3092_left : Option (Grid 12) := box27686_30_gram3092_leftRows.map Grid.ofRows
private theorem box27686_30_gram3092_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3092_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram3092_left := by decide +kernel

private def box27686_30_gram3092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3092_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram3092_right : Option (Grid 12) := box27686_30_gram3092_rightRows.map Grid.ofRows
private theorem box27686_30_gram3092_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3092_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram3092_right := by decide +kernel

private def box27686_30_gram3093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3092_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_30_gram3093_run0 : Option (Grid 12) := box27686_30_gram3093_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3093_run0_eq : (box27686_30_gram3092_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_30_gram3093_run0 := by decide +kernel

private theorem box27686_30_gram3093_run : box27686_30_gram3092_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_30_gram3093_run0 :=
  box27686_30_gram3093_run0_eq

def box27686_30_gram3093 : Tree 12 := .close 2 0xa7517531
private theorem box27686_30_gram3093_checked : box27686_30_gram3093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3092_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3093_run (by decide +kernel)

private def box27686_30_gram3094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3092_right.bind (run row27686Orientation.signs 32 0x1083807387a281a280a270a2a0828132a2718261213086b996b898b661a58193a671967186b996b898b661a5a67196718621762182a032a086b998b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213032a76175a3514351a051503140317621327021309753765391436352615254715371527143517051954132702130632032a7807375a154a1a471a371437170517031))).map Grid.toRows)
private def box27686_30_gram3094_run0 : Option (Grid 12) := box27686_30_gram3094_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3094_run0_eq : (box27686_30_gram3092_right.bind (run row27686Orientation.signs 32 0x1083807387a281a280a270a2a0828132a2718261213086b996b898b661a58193a671967186b996b898b661a5a67196718621762182a032a086b998b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213032a76175a3514351a051503140317621327021309753765391436352615254715371527143517051954132702130632032a7807375a154a1a471a371437170517031)) = box27686_30_gram3094_run0 := by decide +kernel

private def box27686_30_gram3094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3094_run0.bind (run row27686Orientation.signs 32 0x1083807387a281a280a270a2a0828132a2718261213086b996b898b661a58193a671967186b996b898b661a5a67196718621762182a032a086b998b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213032a7))).map Grid.toRows)
private def box27686_30_gram3094_run32 : Option (Grid 12) := box27686_30_gram3094_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3094_run32_eq : (box27686_30_gram3094_run0.bind (run row27686Orientation.signs 32 0x1083807387a281a280a270a2a0828132a2718261213086b996b898b661a58193a671967186b996b898b661a5a67196718621762182a032a086b998b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213032a7)) = box27686_30_gram3094_run32 := by decide +kernel

private def box27686_30_gram3094_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3094_run32.bind (run row27686Orientation.signs 31 0x1083807387a281a280a270a2a0828132a2718261213086b996b898b661a58193a671967186b996b898b661a5a67196718621762182a032a086b998b661a5))).map Grid.toRows)
private def box27686_30_gram3094_run64 : Option (Grid 12) := box27686_30_gram3094_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3094_run64_eq : (box27686_30_gram3094_run32.bind (run row27686Orientation.signs 31 0x1083807387a281a280a270a2a0828132a2718261213086b996b898b661a58193a671967186b996b898b661a5a67196718621762182a032a086b998b661a5)) = box27686_30_gram3094_run64 := by decide +kernel

private theorem box27686_30_gram3094_run : box27686_30_gram3092_right.bind (run row27686Orientation.signs 95 0x1083807387a281a280a270a2a0828132a2718261213086b996b898b661a58193a671967186b996b898b661a5a67196718621762182a032a086b998b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213032a76175a3514351a051503140317621327021309753765391436352615254715371527143517051954132702130632032a7807375a154a1a471a371437170517031) = box27686_30_gram3094_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x1083807387a281a280a270a2a0828132a2718261213086b996b898b661a58193a671967186b996b898b661a5a67196718621762182a032a086b998b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213032a76175a3514351a051503140317621327021309753765391436352615254715371527143517051954132702130632032a7807375a154a1a471a371437170517031 box27686_30_gram3094_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x1083807387a281a280a270a2a0828132a2718261213086b996b898b661a58193a671967186b996b898b661a5a67196718621762182a032a086b998b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213032a7 box27686_30_gram3094_run32_eq (box27686_30_gram3094_run64_eq))

def box27686_30_gram3094 : Tree 12 := .close 95 0x1083807387a281a280a270a2a0828132a2718261213086b996b898b661a58193a671967186b996b898b661a5a67196718621762182a032a086b998b661a5a6719671a27186217621213086b998b661a5a671967182618621762198a082a032a0a94086b961a596759753a6719571a2714031762198a0a9409540213032a76175a3514351a051503140317621327021309753765391436352615254715371527143517051954132702130632032a7807375a154a1a471a371437170517031
private theorem box27686_30_gram3094_checked : box27686_30_gram3094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3092_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3094_run (by decide +kernel)

def box27686_30_gram3092 : Tree 12 := .split 7 0x60212130321021303210213075a1 1 7 (-62734214503372) box27686_30_gram3093 box27686_30_gram3094
private theorem box27686_30_gram3092_checked : box27686_30_gram3092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3088_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3092_run box27686_30_gram3092_left_eq box27686_30_gram3092_right_eq box27686_30_gram3093_checked box27686_30_gram3094_checked

def box27686_30_gram3088 : Tree 12 := .split 6 0xa2735073a371327175317031 1 10 (130922616308685) box27686_30_gram3089 box27686_30_gram3092
theorem box27686_30_gram3088_checked : box27686_30_gram3088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3066_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3088_run box27686_30_gram3088_left_eq box27686_30_gram3088_right_eq box27686_30_gram3089_checked box27686_30_gram3092_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

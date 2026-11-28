module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box14.Bounds

/-! # Gram checks for row 27029 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram49_left.bind (run row27029Orientation.signs 5 0xb451b0515431a1b553b1))).map Grid.toRows)
private def box27029_14_gram50_run0 : Option (Grid 12) := box27029_14_gram50_run0Rows.map Grid.ofRows
private theorem box27029_14_gram50_run0_eq : (box27029_14_gram49_left.bind (run row27029Orientation.signs 5 0xb451b0515431a1b553b1)) = box27029_14_gram50_run0 := by decide +kernel

private theorem box27029_14_gram50_run : box27029_14_gram49_left.bind (run row27029Orientation.signs 5 0xb451b0515431a1b553b1) = box27029_14_gram50_run0 :=
  box27029_14_gram50_run0_eq

private def box27029_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram50_run0 0 0 3 11 (-45539705961011) false).map Grid.toRows)
private def box27029_14_gram50_left : Option (Grid 12) := box27029_14_gram50_leftRows.map Grid.ofRows
private theorem box27029_14_gram50_left_eq : splitChild? row27029Orientation.signs box27029_14_gram50_run0 0 0 3 11 (-45539705961011) false = box27029_14_gram50_left := by decide +kernel

private def box27029_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram50_run0 0 0 3 11 (-45539705961011) true).map Grid.toRows)
private def box27029_14_gram50_right : Option (Grid 12) := box27029_14_gram50_rightRows.map Grid.ofRows
private theorem box27029_14_gram50_right_eq : splitChild? row27029Orientation.signs box27029_14_gram50_run0 0 0 3 11 (-45539705961011) true = box27029_14_gram50_right := by decide +kernel

private def box27029_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram50_left.bind (run row27029Orientation.signs 6 0x81b3814384b3b253b431b031))).map Grid.toRows)
private def box27029_14_gram51_run0 : Option (Grid 12) := box27029_14_gram51_run0Rows.map Grid.ofRows
private theorem box27029_14_gram51_run0_eq : (box27029_14_gram50_left.bind (run row27029Orientation.signs 6 0x81b3814384b3b253b431b031)) = box27029_14_gram51_run0 := by decide +kernel

private theorem box27029_14_gram51_run : box27029_14_gram50_left.bind (run row27029Orientation.signs 6 0x81b3814384b3b253b431b031) = box27029_14_gram51_run0 :=
  box27029_14_gram51_run0_eq

private def box27029_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram51_run0 0 0 1 11 (97612575437203) false).map Grid.toRows)
private def box27029_14_gram51_left : Option (Grid 12) := box27029_14_gram51_leftRows.map Grid.ofRows
private theorem box27029_14_gram51_left_eq : splitChild? row27029Orientation.signs box27029_14_gram51_run0 0 0 1 11 (97612575437203) false = box27029_14_gram51_left := by decide +kernel

private def box27029_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram51_run0 0 0 1 11 (97612575437203) true).map Grid.toRows)
private def box27029_14_gram51_right : Option (Grid 12) := box27029_14_gram51_rightRows.map Grid.ofRows
private theorem box27029_14_gram51_right_eq : splitChild? row27029Orientation.signs box27029_14_gram51_run0 0 0 1 11 (97612575437203) true = box27029_14_gram51_right := by decide +kernel

private def box27029_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram51_left.bind (run row27029Orientation.signs 27 0x9532321092b632959354b9a395a39253a3b121b05410b210321095baa3b8a3b5a1b5ba7593b453b150b1b781b751b431b031502121b0))).map Grid.toRows)
private def box27029_14_gram52_run0 : Option (Grid 12) := box27029_14_gram52_run0Rows.map Grid.ofRows
private theorem box27029_14_gram52_run0_eq : (box27029_14_gram51_left.bind (run row27029Orientation.signs 27 0x9532321092b632959354b9a395a39253a3b121b05410b210321095baa3b8a3b5a1b5ba7593b453b150b1b781b751b431b031502121b0)) = box27029_14_gram52_run0 := by decide +kernel

private theorem box27029_14_gram52_run : box27029_14_gram51_left.bind (run row27029Orientation.signs 27 0x9532321092b632959354b9a395a39253a3b121b05410b210321095baa3b8a3b5a1b5ba7593b453b150b1b781b751b431b031502121b0) = box27029_14_gram52_run0 :=
  box27029_14_gram52_run0_eq

def box27029_14_gram52 : Tree 12 := .close 27 0x9532321092b632959354b9a395a39253a3b121b05410b210321095baa3b8a3b5a1b5ba7593b453b150b1b781b751b431b031502121b0
private theorem box27029_14_gram52_checked : box27029_14_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram52_run (by decide +kernel)

private def box27029_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram51_right.bind (run row27029Orientation.signs 32 0x95ba321093b4b9a3b953a3b121b093b4a394b953a17593b4b953a3b8a1b5ba7593b4b953904385b1b78164a9a4b8a3b571b5ba7593b4b9538543b78193b484b381b3605254b153b1b431))).map Grid.toRows)
private def box27029_14_gram53_run0 : Option (Grid 12) := box27029_14_gram53_run0Rows.map Grid.ofRows
private theorem box27029_14_gram53_run0_eq : (box27029_14_gram51_right.bind (run row27029Orientation.signs 32 0x95ba321093b4b9a3b953a3b121b093b4a394b953a17593b4b953a3b8a1b5ba7593b4b953904385b1b78164a9a4b8a3b571b5ba7593b4b9538543b78193b484b381b3605254b153b1b431)) = box27029_14_gram53_run0 := by decide +kernel

private def box27029_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram53_run0.bind (run row27029Orientation.signs 5 0x95ba321093b4b9a3b953))).map Grid.toRows)
private def box27029_14_gram53_run32 : Option (Grid 12) := box27029_14_gram53_run32Rows.map Grid.ofRows
private theorem box27029_14_gram53_run32_eq : (box27029_14_gram53_run0.bind (run row27029Orientation.signs 5 0x95ba321093b4b9a3b953)) = box27029_14_gram53_run32 := by decide +kernel

private theorem box27029_14_gram53_run : box27029_14_gram51_right.bind (run row27029Orientation.signs 37 0x95ba321093b4b9a3b953a3b121b093b4a394b953a17593b4b953a3b8a1b5ba7593b4b953904385b1b78164a9a4b8a3b571b5ba7593b4b9538543b78193b484b381b3605254b153b1b431) = box27029_14_gram53_run32 :=
  run_from_eq row27029Orientation.signs 32 5 0x95ba321093b4b9a3b953a3b121b093b4a394b953a17593b4b953a3b8a1b5ba7593b4b953904385b1b78164a9a4b8a3b571b5ba7593b4b9538543b78193b484b381b3605254b153b1b431 box27029_14_gram53_run0_eq (box27029_14_gram53_run32_eq)

private def box27029_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram53_run32 0 0 3 11 (-53920377812161) false).map Grid.toRows)
private def box27029_14_gram53_left : Option (Grid 12) := box27029_14_gram53_leftRows.map Grid.ofRows
private theorem box27029_14_gram53_left_eq : splitChild? row27029Orientation.signs box27029_14_gram53_run32 0 0 3 11 (-53920377812161) false = box27029_14_gram53_left := by decide +kernel

private def box27029_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram53_run32 0 0 3 11 (-53920377812161) true).map Grid.toRows)
private def box27029_14_gram53_right : Option (Grid 12) := box27029_14_gram53_rightRows.map Grid.ofRows
private theorem box27029_14_gram53_right_eq : splitChild? row27029Orientation.signs box27029_14_gram53_run32 0 0 3 11 (-53920377812161) true = box27029_14_gram53_right := by decide +kernel

private def box27029_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram53_left.bind (run row27029Orientation.signs 22 0x50415490954090b660b49054b9a395a3ba5364a9a4b8a3b8a875a3b493b485b354b3b95353b150b1b431b031))).map Grid.toRows)
private def box27029_14_gram54_run0 : Option (Grid 12) := box27029_14_gram54_run0Rows.map Grid.ofRows
private theorem box27029_14_gram54_run0_eq : (box27029_14_gram53_left.bind (run row27029Orientation.signs 22 0x50415490954090b660b49054b9a395a3ba5364a9a4b8a3b8a875a3b493b485b354b3b95353b150b1b431b031)) = box27029_14_gram54_run0 := by decide +kernel

private theorem box27029_14_gram54_run : box27029_14_gram53_left.bind (run row27029Orientation.signs 22 0x50415490954090b660b49054b9a395a3ba5364a9a4b8a3b8a875a3b493b485b354b3b95353b150b1b431b031) = box27029_14_gram54_run0 :=
  box27029_14_gram54_run0_eq

def box27029_14_gram54 : Tree 12 := .close 22 0x50415490954090b660b49054b9a395a3ba5364a9a4b8a3b8a875a3b493b485b354b3b95353b150b1b431b031
private theorem box27029_14_gram54_checked : box27029_14_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram54_run (by decide +kernel)

private def box27029_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram53_right.bind (run row27029Orientation.signs 30 0x32b6b296639593b463b465b3b9a395a3b96392536320b21064a9a4b8a3b83295a87563b460b4935485b354b395a392536052a3b153b150b1b431b031))).map Grid.toRows)
private def box27029_14_gram55_run0 : Option (Grid 12) := box27029_14_gram55_run0Rows.map Grid.ofRows
private theorem box27029_14_gram55_run0_eq : (box27029_14_gram53_right.bind (run row27029Orientation.signs 30 0x32b6b296639593b463b465b3b9a395a3b96392536320b21064a9a4b8a3b83295a87563b460b4935485b354b395a392536052a3b153b150b1b431b031)) = box27029_14_gram55_run0 := by decide +kernel

private theorem box27029_14_gram55_run : box27029_14_gram53_right.bind (run row27029Orientation.signs 30 0x32b6b296639593b463b465b3b9a395a3b96392536320b21064a9a4b8a3b83295a87563b460b4935485b354b395a392536052a3b153b150b1b431b031) = box27029_14_gram55_run0 :=
  box27029_14_gram55_run0_eq

def box27029_14_gram55 : Tree 12 := .close 30 0x32b6b296639593b463b465b3b9a395a3b96392536320b21064a9a4b8a3b83295a87563b460b4935485b354b395a392536052a3b153b150b1b431b031
private theorem box27029_14_gram55_checked : box27029_14_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram55_run (by decide +kernel)

def box27029_14_gram53 : Tree 12 := .split 37 0x95ba321093b4b9a3b953a3b121b093b4a394b953a17593b4b953a3b8a1b5ba7593b4b953904385b1b78164a9a4b8a3b571b5ba7593b4b9538543b78193b484b381b3605254b153b1b431 3 11 (-53920377812161) box27029_14_gram54 box27029_14_gram55
private theorem box27029_14_gram53_checked : box27029_14_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram53_run box27029_14_gram53_left_eq box27029_14_gram53_right_eq box27029_14_gram54_checked box27029_14_gram55_checked

def box27029_14_gram51 : Tree 12 := .split 6 0x81b3814384b3b253b431b031 1 11 (97612575437203) box27029_14_gram52 box27029_14_gram53
private theorem box27029_14_gram51_checked : box27029_14_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram51_run box27029_14_gram51_left_eq box27029_14_gram51_right_eq box27029_14_gram52_checked box27029_14_gram53_checked

private def box27029_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram50_right.bind (run row27029Orientation.signs 32 0x935482b3a08232b1b251a05142315021a28021305410321095ba82b3b94332b1b251a0515021213032102130321021b032808043b2514251b051502121b0b21074b8a3b865a793b463b484b380b3b253605250b1b431b031))).map Grid.toRows)
private def box27029_14_gram56_run0 : Option (Grid 12) := box27029_14_gram56_run0Rows.map Grid.ofRows
private theorem box27029_14_gram56_run0_eq : (box27029_14_gram50_right.bind (run row27029Orientation.signs 32 0x935482b3a08232b1b251a05142315021a28021305410321095ba82b3b94332b1b251a0515021213032102130321021b032808043b2514251b051502121b0b21074b8a3b865a793b463b484b380b3b253605250b1b431b031)) = box27029_14_gram56_run0 := by decide +kernel

private def box27029_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram56_run0.bind (run row27029Orientation.signs 12 0x935482b3a08232b1b251a05142315021a280213054103210))).map Grid.toRows)
private def box27029_14_gram56_run32 : Option (Grid 12) := box27029_14_gram56_run32Rows.map Grid.ofRows
private theorem box27029_14_gram56_run32_eq : (box27029_14_gram56_run0.bind (run row27029Orientation.signs 12 0x935482b3a08232b1b251a05142315021a280213054103210)) = box27029_14_gram56_run32 := by decide +kernel

private theorem box27029_14_gram56_run : box27029_14_gram50_right.bind (run row27029Orientation.signs 44 0x935482b3a08232b1b251a05142315021a28021305410321095ba82b3b94332b1b251a0515021213032102130321021b032808043b2514251b051502121b0b21074b8a3b865a793b463b484b380b3b253605250b1b431b031) = box27029_14_gram56_run32 :=
  run_from_eq row27029Orientation.signs 32 12 0x935482b3a08232b1b251a05142315021a28021305410321095ba82b3b94332b1b251a0515021213032102130321021b032808043b2514251b051502121b0b21074b8a3b865a793b463b484b380b3b253605250b1b431b031 box27029_14_gram56_run0_eq (box27029_14_gram56_run32_eq)

private def box27029_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram56_run32 0 0 1 11 (97612575437203) false).map Grid.toRows)
private def box27029_14_gram56_left : Option (Grid 12) := box27029_14_gram56_leftRows.map Grid.ofRows
private theorem box27029_14_gram56_left_eq : splitChild? row27029Orientation.signs box27029_14_gram56_run32 0 0 1 11 (97612575437203) false = box27029_14_gram56_left := by decide +kernel

private def box27029_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram56_run32 0 0 1 11 (97612575437203) true).map Grid.toRows)
private def box27029_14_gram56_right : Option (Grid 12) := box27029_14_gram56_rightRows.map Grid.ofRows
private theorem box27029_14_gram56_right_eq : splitChild? row27029Orientation.signs box27029_14_gram56_run32 0 0 1 11 (97612575437203) true = box27029_14_gram56_right := by decide +kernel

private def box27029_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram56_left.bind (run row27029Orientation.signs 32 0xb952b9429542b251423121b0b210321042a992b6a475925495b354b321b34283a2539253b943a382a3727352a3b173b153b152b132b1b751b251b051b431b231b031b7217421a2802130b2103210))).map Grid.toRows)
private def box27029_14_gram57_run0 : Option (Grid 12) := box27029_14_gram57_run0Rows.map Grid.ofRows
private theorem box27029_14_gram57_run0_eq : (box27029_14_gram56_left.bind (run row27029Orientation.signs 32 0xb952b9429542b251423121b0b210321042a992b6a475925495b354b321b34283a2539253b943a382a3727352a3b173b153b152b132b1b751b251b051b431b231b031b7217421a2802130b2103210)) = box27029_14_gram57_run0 := by decide +kernel

private def box27029_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram57_run0.bind (run row27029Orientation.signs 7 0xb952b9429542b251423121b0b210))).map Grid.toRows)
private def box27029_14_gram57_run32 : Option (Grid 12) := box27029_14_gram57_run32Rows.map Grid.ofRows
private theorem box27029_14_gram57_run32_eq : (box27029_14_gram57_run0.bind (run row27029Orientation.signs 7 0xb952b9429542b251423121b0b210)) = box27029_14_gram57_run32 := by decide +kernel

private theorem box27029_14_gram57_run : box27029_14_gram56_left.bind (run row27029Orientation.signs 39 0xb952b9429542b251423121b0b210321042a992b6a475925495b354b321b34283a2539253b943a382a3727352a3b173b153b152b132b1b751b251b051b431b231b031b7217421a2802130b2103210) = box27029_14_gram57_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0xb952b9429542b251423121b0b210321042a992b6a475925495b354b321b34283a2539253b943a382a3727352a3b173b153b152b132b1b751b251b051b431b231b031b7217421a2802130b2103210 box27029_14_gram57_run0_eq (box27029_14_gram57_run32_eq)

def box27029_14_gram57 : Tree 12 := .close 39 0xb952b9429542b251423121b0b210321042a992b6a475925495b354b321b34283a2539253b943a382a3727352a3b173b153b152b132b1b751b251b051b431b231b031b7217421a2802130b2103210
private theorem box27029_14_gram57_checked : box27029_14_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box27029_14_gram57_run (by decide +kernel)

private def box27029_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram56_right.bind (run row27029Orientation.signs 32 0x42b6b294b9639253b943635242312130321064a932b892b6a47593b4a6b365b364b3b963b9436352742121b05410b21052103210a3b5ba7593b463b465b3b953b943a3b153b150b1b781b051b4314231b031b721213063203210))).map Grid.toRows)
private def box27029_14_gram58_run0 : Option (Grid 12) := box27029_14_gram58_run0Rows.map Grid.ofRows
private theorem box27029_14_gram58_run0_eq : (box27029_14_gram56_right.bind (run row27029Orientation.signs 32 0x42b6b294b9639253b943635242312130321064a932b892b6a47593b4a6b365b364b3b963b9436352742121b05410b21052103210a3b5ba7593b463b465b3b953b943a3b153b150b1b781b051b4314231b031b721213063203210)) = box27029_14_gram58_run0 := by decide +kernel

private def box27029_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram58_run0.bind (run row27029Orientation.signs 13 0x42b6b294b9639253b943635242312130321064a932b892b6a475))).map Grid.toRows)
private def box27029_14_gram58_run32 : Option (Grid 12) := box27029_14_gram58_run32Rows.map Grid.ofRows
private theorem box27029_14_gram58_run32_eq : (box27029_14_gram58_run0.bind (run row27029Orientation.signs 13 0x42b6b294b9639253b943635242312130321064a932b892b6a475)) = box27029_14_gram58_run32 := by decide +kernel

private theorem box27029_14_gram58_run : box27029_14_gram56_right.bind (run row27029Orientation.signs 45 0x42b6b294b9639253b943635242312130321064a932b892b6a47593b4a6b365b364b3b963b9436352742121b05410b21052103210a3b5ba7593b463b465b3b953b943a3b153b150b1b781b051b4314231b031b721213063203210) = box27029_14_gram58_run32 :=
  run_from_eq row27029Orientation.signs 32 13 0x42b6b294b9639253b943635242312130321064a932b892b6a47593b4a6b365b364b3b963b9436352742121b05410b21052103210a3b5ba7593b463b465b3b953b943a3b153b150b1b781b051b4314231b031b721213063203210 box27029_14_gram58_run0_eq (box27029_14_gram58_run32_eq)

def box27029_14_gram58 : Tree 12 := .close 45 0x42b6b294b9639253b943635242312130321064a932b892b6a47593b4a6b365b364b3b963b9436352742121b05410b21052103210a3b5ba7593b463b465b3b953b943a3b153b150b1b781b051b4314231b031b721213063203210
private theorem box27029_14_gram58_checked : box27029_14_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box27029_14_gram58_run (by decide +kernel)

def box27029_14_gram56 : Tree 12 := .split 44 0x935482b3a08232b1b251a05142315021a28021305410321095ba82b3b94332b1b251a0515021213032102130321021b032808043b2514251b051502121b0b21074b8a3b865a793b463b484b380b3b253605250b1b431b031 1 11 (97612575437203) box27029_14_gram57 box27029_14_gram58
private theorem box27029_14_gram56_checked : box27029_14_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box27029_14_gram56_run box27029_14_gram56_left_eq box27029_14_gram56_right_eq box27029_14_gram57_checked box27029_14_gram58_checked

def box27029_14_gram50 : Tree 12 := .split 5 0xb451b0515431a1b553b1 3 11 (-45539705961011) box27029_14_gram51 box27029_14_gram56
theorem box27029_14_gram50_checked : box27029_14_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box27029_14_gram50_run box27029_14_gram50_left_eq box27029_14_gram50_right_eq box27029_14_gram51_checked box27029_14_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

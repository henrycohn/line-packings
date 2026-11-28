module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box06.Bounds

/-! # Gram checks for row 21109 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram2_right.bind (run row21109Orientation.signs 32 0xa2538253654360527132a051423165215021634061402130321065436052a13265215321502163406140213032106540213054103210b1a57385a1325321502121303210a25321303210))).map Grid.toRows)
private def box21109_6_gram14_run0 : Option (Grid 12) := box21109_6_gram14_run0Rows.map Grid.ofRows
private theorem box21109_6_gram14_run0_eq : (box21109_6_gram2_right.bind (run row21109Orientation.signs 32 0xa2538253654360527132a051423165215021634061402130321065436052a13265215321502163406140213032106540213054103210b1a57385a1325321502121303210a25321303210)) = box21109_6_gram14_run0 := by decide +kernel

private def box21109_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram14_run0.bind (run row21109Orientation.signs 5 0xa2538253654360527132))).map Grid.toRows)
private def box21109_6_gram14_run32 : Option (Grid 12) := box21109_6_gram14_run32Rows.map Grid.ofRows
private theorem box21109_6_gram14_run32_eq : (box21109_6_gram14_run0.bind (run row21109Orientation.signs 5 0xa2538253654360527132)) = box21109_6_gram14_run32 := by decide +kernel

private theorem box21109_6_gram14_run : box21109_6_gram2_right.bind (run row21109Orientation.signs 37 0xa2538253654360527132a051423165215021634061402130321065436052a13265215321502163406140213032106540213054103210b1a57385a1325321502121303210a25321303210) = box21109_6_gram14_run32 :=
  run_from_eq row21109Orientation.signs 32 5 0xa2538253654360527132a051423165215021634061402130321065436052a13265215321502163406140213032106540213054103210b1a57385a1325321502121303210a25321303210 box21109_6_gram14_run0_eq (box21109_6_gram14_run32_eq)

private def box21109_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_6_gram14_run32 0 0 0 7 (175357862676377) false).map Grid.toRows)
private def box21109_6_gram14_left : Option (Grid 12) := box21109_6_gram14_leftRows.map Grid.ofRows
private theorem box21109_6_gram14_left_eq : splitChild? row21109Orientation.signs box21109_6_gram14_run32 0 0 0 7 (175357862676377) false = box21109_6_gram14_left := by decide +kernel

private def box21109_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_6_gram14_run32 0 0 0 7 (175357862676377) true).map Grid.toRows)
private def box21109_6_gram14_right : Option (Grid 12) := box21109_6_gram14_rightRows.map Grid.ofRows
private theorem box21109_6_gram14_right_eq : splitChild? row21109Orientation.signs box21109_6_gram14_run32 0 0 0 7 (175357862676377) true = box21109_6_gram14_right := by decide +kernel

private def box21109_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram14_left.bind (run row21109Orientation.signs 32 0xb29692a3b2739273a25373b2b3929632537196a0934063b9a6b8a3b8b7a873a892b790b7b396b296a05492a3a093b283b0839273a2536052a732a490964086409340634086baa6b8a3b8b7a890b7b396b064a05492a3a093b083b4638453a25365436052a73286715371a690a4909640864063406140b7a890b7b497b387b0838453a25365436052a7327132803253718271904163407420b7a873a891b7b397a793745365436052a732813253718271762165217321634061407120))).map Grid.toRows)
private def box21109_6_gram15_run0 : Option (Grid 12) := box21109_6_gram15_run0Rows.map Grid.ofRows
private theorem box21109_6_gram15_run0_eq : (box21109_6_gram14_left.bind (run row21109Orientation.signs 32 0xb29692a3b2739273a25373b2b3929632537196a0934063b9a6b8a3b8b7a873a892b790b7b396b296a05492a3a093b283b0839273a2536052a732a490964086409340634086baa6b8a3b8b7a890b7b396b064a05492a3a093b083b4638453a25365436052a73286715371a690a4909640864063406140b7a890b7b497b387b0838453a25365436052a7327132803253718271904163407420b7a873a891b7b397a793745365436052a732813253718271762165217321634061407120)) = box21109_6_gram15_run0 := by decide +kernel

private def box21109_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram15_run0.bind (run row21109Orientation.signs 32 0xb29692a3b2739273a25373b2b3929632537196a0934063b9a6b8a3b8b7a873a892b790b7b396b296a05492a3a093b283b0839273a2536052a732a490964086409340634086baa6b8a3b8b7a890b7b396b064a05492a3a093b083b4638453a25365436052a73286715371a690a4909640864063406140b7a890b7b497))).map Grid.toRows)
private def box21109_6_gram15_run32 : Option (Grid 12) := box21109_6_gram15_run32Rows.map Grid.ofRows
private theorem box21109_6_gram15_run32_eq : (box21109_6_gram15_run0.bind (run row21109Orientation.signs 32 0xb29692a3b2739273a25373b2b3929632537196a0934063b9a6b8a3b8b7a873a892b790b7b396b296a05492a3a093b283b0839273a2536052a732a490964086409340634086baa6b8a3b8b7a890b7b396b064a05492a3a093b083b4638453a25365436052a73286715371a690a4909640864063406140b7a890b7b497)) = box21109_6_gram15_run32 := by decide +kernel

private def box21109_6_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram15_run32.bind (run row21109Orientation.signs 30 0xb29692a3b2739273a25373b2b3929632537196a0934063b9a6b8a3b8b7a873a892b790b7b396b296a05492a3a093b283b0839273a2536052a732a490))).map Grid.toRows)
private def box21109_6_gram15_run64 : Option (Grid 12) := box21109_6_gram15_run64Rows.map Grid.ofRows
private theorem box21109_6_gram15_run64_eq : (box21109_6_gram15_run32.bind (run row21109Orientation.signs 30 0xb29692a3b2739273a25373b2b3929632537196a0934063b9a6b8a3b8b7a873a892b790b7b396b296a05492a3a093b283b0839273a2536052a732a490)) = box21109_6_gram15_run64 := by decide +kernel

private theorem box21109_6_gram15_run : box21109_6_gram14_left.bind (run row21109Orientation.signs 94 0xb29692a3b2739273a25373b2b3929632537196a0934063b9a6b8a3b8b7a873a892b790b7b396b296a05492a3a093b283b0839273a2536052a732a490964086409340634086baa6b8a3b8b7a890b7b396b064a05492a3a093b083b4638453a25365436052a73286715371a690a4909640864063406140b7a890b7b497b387b0838453a25365436052a7327132803253718271904163407420b7a873a891b7b397a793745365436052a732813253718271762165217321634061407120) = box21109_6_gram15_run64 :=
  run_from_eq row21109Orientation.signs 32 62 0xb29692a3b2739273a25373b2b3929632537196a0934063b9a6b8a3b8b7a873a892b790b7b396b296a05492a3a093b283b0839273a2536052a732a490964086409340634086baa6b8a3b8b7a890b7b396b064a05492a3a093b083b4638453a25365436052a73286715371a690a4909640864063406140b7a890b7b497b387b0838453a25365436052a7327132803253718271904163407420b7a873a891b7b397a793745365436052a732813253718271762165217321634061407120 box21109_6_gram15_run0_eq (run_from_eq row21109Orientation.signs 32 30 0xb29692a3b2739273a25373b2b3929632537196a0934063b9a6b8a3b8b7a873a892b790b7b396b296a05492a3a093b283b0839273a2536052a732a490964086409340634086baa6b8a3b8b7a890b7b396b064a05492a3a093b083b4638453a25365436052a73286715371a690a4909640864063406140b7a890b7b497 box21109_6_gram15_run32_eq (box21109_6_gram15_run64_eq))

def box21109_6_gram15 : Tree 12 := .close 94 0xb29692a3b2739273a25373b2b3929632537196a0934063b9a6b8a3b8b7a873a892b790b7b396b296a05492a3a093b283b0839273a2536052a732a490964086409340634086baa6b8a3b8b7a890b7b396b064a05492a3a093b083b4638453a25365436052a73286715371a690a4909640864063406140b7a890b7b497b387b0838453a25365436052a7327132803253718271904163407420b7a873a891b7b397a793745365436052a732813253718271762165217321634061407120
private theorem box21109_6_gram15_checked : box21109_6_gram15.checkToFrom row21109Orientation.signs (fun _ => false) box21109_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box21109_6_gram15_run (by decide +kernel)

private def box21109_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram14_right.bind (run row21109Orientation.signs 1 0x6140))).map Grid.toRows)
private def box21109_6_gram16_run0 : Option (Grid 12) := box21109_6_gram16_run0Rows.map Grid.ofRows
private theorem box21109_6_gram16_run0_eq : (box21109_6_gram14_right.bind (run row21109Orientation.signs 1 0x6140)) = box21109_6_gram16_run0 := by decide +kernel

private theorem box21109_6_gram16_run : box21109_6_gram14_right.bind (run row21109Orientation.signs 1 0x6140) = box21109_6_gram16_run0 :=
  box21109_6_gram16_run0_eq

private def box21109_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_6_gram16_run0 0 0 0 7 (191420052442109) false).map Grid.toRows)
private def box21109_6_gram16_left : Option (Grid 12) := box21109_6_gram16_leftRows.map Grid.ofRows
private theorem box21109_6_gram16_left_eq : splitChild? row21109Orientation.signs box21109_6_gram16_run0 0 0 0 7 (191420052442109) false = box21109_6_gram16_left := by decide +kernel

private def box21109_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_6_gram16_run0 0 0 0 7 (191420052442109) true).map Grid.toRows)
private def box21109_6_gram16_right : Option (Grid 12) := box21109_6_gram16_rightRows.map Grid.ofRows
private theorem box21109_6_gram16_right_eq : splitChild? row21109Orientation.signs box21109_6_gram16_run0 0 0 0 7 (191420052442109) true = box21109_6_gram16_right := by decide +kernel

private def box21109_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram16_left.bind (run row21109Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21109_6_gram17_run0 : Option (Grid 12) := box21109_6_gram17_run0Rows.map Grid.ofRows
private theorem box21109_6_gram17_run0_eq : (box21109_6_gram16_left.bind (run row21109Orientation.signs 1 0x7320)) = box21109_6_gram17_run0 := by decide +kernel

private theorem box21109_6_gram17_run : box21109_6_gram16_left.bind (run row21109Orientation.signs 1 0x7320) = box21109_6_gram17_run0 :=
  box21109_6_gram17_run0_eq

private def box21109_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_6_gram17_run0 0 0 1 2 (93633564994757) false).map Grid.toRows)
private def box21109_6_gram17_left : Option (Grid 12) := box21109_6_gram17_leftRows.map Grid.ofRows
private theorem box21109_6_gram17_left_eq : splitChild? row21109Orientation.signs box21109_6_gram17_run0 0 0 1 2 (93633564994757) false = box21109_6_gram17_left := by decide +kernel

private def box21109_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_6_gram17_run0 0 0 1 2 (93633564994757) true).map Grid.toRows)
private def box21109_6_gram17_right : Option (Grid 12) := box21109_6_gram17_rightRows.map Grid.ofRows
private theorem box21109_6_gram17_right_eq : splitChild? row21109Orientation.signs box21109_6_gram17_run0 0 0 1 2 (93633564994757) true = box21109_6_gram17_right := by decide +kernel

private def box21109_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram17_left.bind (run row21109Orientation.signs 32 0x612060b7b096b0848043605276b17621b490b46096406140b7a890b7b175b0649054b083b173b4638453654380436052a73263405410b7a8b497b3a5b1a595a3a793b57384537453a2536543635260526542a7327532423165217321532150217420712042103210))).map Grid.toRows)
private def box21109_6_gram18_run0 : Option (Grid 12) := box21109_6_gram18_run0Rows.map Grid.ofRows
private theorem box21109_6_gram18_run0_eq : (box21109_6_gram17_left.bind (run row21109Orientation.signs 32 0x612060b7b096b0848043605276b17621b490b46096406140b7a890b7b175b0649054b083b173b4638453654380436052a73263405410b7a8b497b3a5b1a595a3a793b57384537453a2536543635260526542a7327532423165217321532150217420712042103210)) = box21109_6_gram18_run0 := by decide +kernel

private def box21109_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram18_run0.bind (run row21109Orientation.signs 20 0x612060b7b096b0848043605276b17621b490b46096406140b7a890b7b175b0649054b083b173b463))).map Grid.toRows)
private def box21109_6_gram18_run32 : Option (Grid 12) := box21109_6_gram18_run32Rows.map Grid.ofRows
private theorem box21109_6_gram18_run32_eq : (box21109_6_gram18_run0.bind (run row21109Orientation.signs 20 0x612060b7b096b0848043605276b17621b490b46096406140b7a890b7b175b0649054b083b173b463)) = box21109_6_gram18_run32 := by decide +kernel

private theorem box21109_6_gram18_run : box21109_6_gram17_left.bind (run row21109Orientation.signs 52 0x612060b7b096b0848043605276b17621b490b46096406140b7a890b7b175b0649054b083b173b4638453654380436052a73263405410b7a8b497b3a5b1a595a3a793b57384537453a2536543635260526542a7327532423165217321532150217420712042103210) = box21109_6_gram18_run32 :=
  run_from_eq row21109Orientation.signs 32 20 0x612060b7b096b0848043605276b17621b490b46096406140b7a890b7b175b0649054b083b173b4638453654380436052a73263405410b7a8b497b3a5b1a595a3a793b57384537453a2536543635260526542a7327532423165217321532150217420712042103210 box21109_6_gram18_run0_eq (box21109_6_gram18_run32_eq)

def box21109_6_gram18 : Tree 12 := .close 52 0x612060b7b096b0848043605276b17621b490b46096406140b7a890b7b175b0649054b083b173b4638453654380436052a73263405410b7a8b497b3a5b1a595a3a793b57384537453a2536543635260526542a7327532423165217321532150217420712042103210
private theorem box21109_6_gram18_checked : box21109_6_gram18.checkToFrom row21109Orientation.signs (fun _ => false) box21109_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box21109_6_gram18_run (by decide +kernel)

private def box21109_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram17_right.bind (run row21109Orientation.signs 32 0xb196b976b176b1759174b57376427621964091406140742071204210b7a891b79087749598759854905495a3a7939573a7538453805360526542753242316521732153215021213071203210))).map Grid.toRows)
private def box21109_6_gram19_run0 : Option (Grid 12) := box21109_6_gram19_run0Rows.map Grid.ofRows
private theorem box21109_6_gram19_run0_eq : (box21109_6_gram17_right.bind (run row21109Orientation.signs 32 0xb196b976b176b1759174b57376427621964091406140742071204210b7a891b79087749598759854905495a3a7939573a7538453805360526542753242316521732153215021213071203210)) = box21109_6_gram19_run0 := by decide +kernel

private def box21109_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram19_run0.bind (run row21109Orientation.signs 6 0xb196b976b176b1759174b573))).map Grid.toRows)
private def box21109_6_gram19_run32 : Option (Grid 12) := box21109_6_gram19_run32Rows.map Grid.ofRows
private theorem box21109_6_gram19_run32_eq : (box21109_6_gram19_run0.bind (run row21109Orientation.signs 6 0xb196b976b176b1759174b573)) = box21109_6_gram19_run32 := by decide +kernel

private theorem box21109_6_gram19_run : box21109_6_gram17_right.bind (run row21109Orientation.signs 38 0xb196b976b176b1759174b57376427621964091406140742071204210b7a891b79087749598759854905495a3a7939573a7538453805360526542753242316521732153215021213071203210) = box21109_6_gram19_run32 :=
  run_from_eq row21109Orientation.signs 32 6 0xb196b976b176b1759174b57376427621964091406140742071204210b7a891b79087749598759854905495a3a7939573a7538453805360526542753242316521732153215021213071203210 box21109_6_gram19_run0_eq (box21109_6_gram19_run32_eq)

def box21109_6_gram19 : Tree 12 := .close 38 0xb196b976b176b1759174b57376427621964091406140742071204210b7a891b79087749598759854905495a3a7939573a7538453805360526542753242316521732153215021213071203210
private theorem box21109_6_gram19_checked : box21109_6_gram19.checkToFrom row21109Orientation.signs (fun _ => false) box21109_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box21109_6_gram19_run (by decide +kernel)

def box21109_6_gram17 : Tree 12 := .split 1 0x7320 1 2 (93633564994757) box21109_6_gram18 box21109_6_gram19
private theorem box21109_6_gram17_checked : box21109_6_gram17.checkToFrom row21109Orientation.signs (fun _ => false) box21109_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box21109_6_gram17_run box21109_6_gram17_left_eq box21109_6_gram17_right_eq box21109_6_gram18_checked box21109_6_gram19_checked

private def box21109_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram16_right.bind (run row21109Orientation.signs 26 0xb3a5b583b3a5b583b283b3a5b583b3a5b583b3a5b583b3a5b583b3a5b583b3a5b583b3a5b583b2a8b3a5b5837532827173207120))).map Grid.toRows)
private def box21109_6_gram20_run0 : Option (Grid 12) := box21109_6_gram20_run0Rows.map Grid.ofRows
private theorem box21109_6_gram20_run0_eq : (box21109_6_gram16_right.bind (run row21109Orientation.signs 26 0xb3a5b583b3a5b583b283b3a5b583b3a5b583b3a5b583b3a5b583b3a5b583b3a5b583b3a5b583b2a8b3a5b5837532827173207120)) = box21109_6_gram20_run0 := by decide +kernel

private theorem box21109_6_gram20_run : box21109_6_gram16_right.bind (run row21109Orientation.signs 26 0xb3a5b583b3a5b583b283b3a5b583b3a5b583b3a5b583b3a5b583b3a5b583b3a5b583b3a5b583b2a8b3a5b5837532827173207120) = box21109_6_gram20_run0 :=
  box21109_6_gram20_run0_eq

private def box21109_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_6_gram20_run0 0 0 1 2 (93633564994757) false).map Grid.toRows)
private def box21109_6_gram20_left : Option (Grid 12) := box21109_6_gram20_leftRows.map Grid.ofRows
private theorem box21109_6_gram20_left_eq : splitChild? row21109Orientation.signs box21109_6_gram20_run0 0 0 1 2 (93633564994757) false = box21109_6_gram20_left := by decide +kernel

private def box21109_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_6_gram20_run0 0 0 1 2 (93633564994757) true).map Grid.toRows)
private def box21109_6_gram20_right : Option (Grid 12) := box21109_6_gram20_rightRows.map Grid.ofRows
private theorem box21109_6_gram20_right_eq : splitChild? row21109Orientation.signs box21109_6_gram20_run0 0 0 1 2 (93633564994757) true = box21109_6_gram20_right := by decide +kernel

private def box21109_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram20_left.bind (run row21109Orientation.signs 32 0x74a9a7b8a4b8b497b462746276b1b271b761b261b176b1a5b562a732a132762165216140b2a88453a253605265428271a7514231652153215021712042103210))).map Grid.toRows)
private def box21109_6_gram21_run0 : Option (Grid 12) := box21109_6_gram21_run0Rows.map Grid.ofRows
private theorem box21109_6_gram21_run0_eq : (box21109_6_gram20_left.bind (run row21109Orientation.signs 32 0x74a9a7b8a4b8b497b462746276b1b271b761b261b176b1a5b562a732a132762165216140b2a88453a253605265428271a7514231652153215021712042103210)) = box21109_6_gram21_run0 := by decide +kernel

private theorem box21109_6_gram21_run : box21109_6_gram20_left.bind (run row21109Orientation.signs 32 0x74a9a7b8a4b8b497b462746276b1b271b761b261b176b1a5b562a732a132762165216140b2a88453a253605265428271a7514231652153215021712042103210) = box21109_6_gram21_run0 :=
  box21109_6_gram21_run0_eq

def box21109_6_gram21 : Tree 12 := .close 32 0x74a9a7b8a4b8b497b462746276b1b271b761b261b176b1a5b562a732a132762165216140b2a88453a253605265428271a7514231652153215021712042103210
private theorem box21109_6_gram21_checked : box21109_6_gram21.checkToFrom row21109Orientation.signs (fun _ => false) box21109_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box21109_6_gram21_run (by decide +kernel)

private def box21109_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram20_right.bind (run row21109Orientation.signs 32 0x40a9a4b890b6b096b476b076b084b064a054b083845374538053b4626052a432803276b18271b261762165215321502196406140213074207120541042103210b7a8b2a8b4979087b175985495a3b283b173a7538453a2538253b1a2605265427532a13280328271a75154314231652173215321502121307420712042103210))).map Grid.toRows)
private def box21109_6_gram22_run0 : Option (Grid 12) := box21109_6_gram22_run0Rows.map Grid.ofRows
private theorem box21109_6_gram22_run0_eq : (box21109_6_gram20_right.bind (run row21109Orientation.signs 32 0x40a9a4b890b6b096b476b076b084b064a054b083845374538053b4626052a432803276b18271b261762165215321502196406140213074207120541042103210b7a8b2a8b4979087b175985495a3b283b173a7538453a2538253b1a2605265427532a13280328271a75154314231652173215321502121307420712042103210)) = box21109_6_gram22_run0 := by decide +kernel

private def box21109_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram22_run0.bind (run row21109Orientation.signs 32 0x40a9a4b890b6b096b476b076b084b064a054b083845374538053b4626052a432803276b18271b261762165215321502196406140213074207120541042103210))).map Grid.toRows)
private def box21109_6_gram22_run32 : Option (Grid 12) := box21109_6_gram22_run32Rows.map Grid.ofRows
private theorem box21109_6_gram22_run32_eq : (box21109_6_gram22_run0.bind (run row21109Orientation.signs 32 0x40a9a4b890b6b096b476b076b084b064a054b083845374538053b4626052a432803276b18271b261762165215321502196406140213074207120541042103210)) = box21109_6_gram22_run32 := by decide +kernel

private theorem box21109_6_gram22_run : box21109_6_gram20_right.bind (run row21109Orientation.signs 64 0x40a9a4b890b6b096b476b076b084b064a054b083845374538053b4626052a432803276b18271b261762165215321502196406140213074207120541042103210b7a8b2a8b4979087b175985495a3b283b173a7538453a2538253b1a2605265427532a13280328271a75154314231652173215321502121307420712042103210) = box21109_6_gram22_run32 :=
  run_from_eq row21109Orientation.signs 32 32 0x40a9a4b890b6b096b476b076b084b064a054b083845374538053b4626052a432803276b18271b261762165215321502196406140213074207120541042103210b7a8b2a8b4979087b175985495a3b283b173a7538453a2538253b1a2605265427532a13280328271a75154314231652173215321502121307420712042103210 box21109_6_gram22_run0_eq (box21109_6_gram22_run32_eq)

def box21109_6_gram22 : Tree 12 := .close 64 0x40a9a4b890b6b096b476b076b084b064a054b083845374538053b4626052a432803276b18271b261762165215321502196406140213074207120541042103210b7a8b2a8b4979087b175985495a3b283b173a7538453a2538253b1a2605265427532a13280328271a75154314231652173215321502121307420712042103210
private theorem box21109_6_gram22_checked : box21109_6_gram22.checkToFrom row21109Orientation.signs (fun _ => false) box21109_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box21109_6_gram22_run (by decide +kernel)

def box21109_6_gram20 : Tree 12 := .split 26 0xb3a5b583b3a5b583b283b3a5b583b3a5b583b3a5b583b3a5b583b3a5b583b3a5b583b3a5b583b2a8b3a5b5837532827173207120 1 2 (93633564994757) box21109_6_gram21 box21109_6_gram22
private theorem box21109_6_gram20_checked : box21109_6_gram20.checkToFrom row21109Orientation.signs (fun _ => false) box21109_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box21109_6_gram20_run box21109_6_gram20_left_eq box21109_6_gram20_right_eq box21109_6_gram21_checked box21109_6_gram22_checked

def box21109_6_gram16 : Tree 12 := .split 1 0x6140 0 7 (191420052442109) box21109_6_gram17 box21109_6_gram20
private theorem box21109_6_gram16_checked : box21109_6_gram16.checkToFrom row21109Orientation.signs (fun _ => false) box21109_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box21109_6_gram16_run box21109_6_gram16_left_eq box21109_6_gram16_right_eq box21109_6_gram17_checked box21109_6_gram20_checked

def box21109_6_gram14 : Tree 12 := .split 37 0xa2538253654360527132a051423165215021634061402130321065436052a13265215321502163406140213032106540213054103210b1a57385a1325321502121303210a25321303210 0 7 (175357862676377) box21109_6_gram15 box21109_6_gram16
theorem box21109_6_gram14_checked : box21109_6_gram14.checkToFrom row21109Orientation.signs (fun _ => false) box21109_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box21109_6_gram14_run box21109_6_gram14_left_eq box21109_6_gram14_right_eq box21109_6_gram15_checked box21109_6_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

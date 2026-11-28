module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

/-! # Gram checks for row 27658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram104_left.bind (run row27658Orientation.signs 5 0xb3849753435095405471))).map Grid.toRows)
private def box27658_8_gram105_run0 : Option (Grid 12) := box27658_8_gram105_run0Rows.map Grid.ofRows
private theorem box27658_8_gram105_run0_eq : (box27658_8_gram104_left.bind (run row27658Orientation.signs 5 0xb3849753435095405471)) = box27658_8_gram105_run0 := by decide +kernel

private theorem box27658_8_gram105_run : box27658_8_gram104_left.bind (run row27658Orientation.signs 5 0xb3849753435095405471) = box27658_8_gram105_run0 :=
  box27658_8_gram105_run0_eq

private def box27658_8_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram105_run0 0 0 0 7 (101921112011968) false).map Grid.toRows)
private def box27658_8_gram105_left : Option (Grid 12) := box27658_8_gram105_leftRows.map Grid.ofRows
private theorem box27658_8_gram105_left_eq : splitChild? row27658Orientation.signs box27658_8_gram105_run0 0 0 0 7 (101921112011968) false = box27658_8_gram105_left := by decide +kernel

private def box27658_8_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram105_run0 0 0 0 7 (101921112011968) true).map Grid.toRows)
private def box27658_8_gram105_right : Option (Grid 12) := box27658_8_gram105_rightRows.map Grid.ofRows
private theorem box27658_8_gram105_right_eq : splitChild? row27658Orientation.signs box27658_8_gram105_run0 0 0 0 7 (101921112011968) true = box27658_8_gram105_right := by decide +kernel

private def box27658_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram105_left.bind (run row27658Orientation.signs 15 0xb290b1702130b0845074b083807342534371407192703270974097307310))).map Grid.toRows)
private def box27658_8_gram106_run0 : Option (Grid 12) := box27658_8_gram106_run0Rows.map Grid.ofRows
private theorem box27658_8_gram106_run0_eq : (box27658_8_gram105_left.bind (run row27658Orientation.signs 15 0xb290b1702130b0845074b083807342534371407192703270974097307310)) = box27658_8_gram106_run0 := by decide +kernel

private theorem box27658_8_gram106_run : box27658_8_gram105_left.bind (run row27658Orientation.signs 15 0xb290b1702130b0845074b083807342534371407192703270974097307310) = box27658_8_gram106_run0 :=
  box27658_8_gram106_run0_eq

private def box27658_8_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram106_run0 0 0 1 7 (-85784143489685) false).map Grid.toRows)
private def box27658_8_gram106_left : Option (Grid 12) := box27658_8_gram106_leftRows.map Grid.ofRows
private theorem box27658_8_gram106_left_eq : splitChild? row27658Orientation.signs box27658_8_gram106_run0 0 0 1 7 (-85784143489685) false = box27658_8_gram106_left := by decide +kernel

private def box27658_8_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram106_run0 0 0 1 7 (-85784143489685) true).map Grid.toRows)
private def box27658_8_gram106_right : Option (Grid 12) := box27658_8_gram106_rightRows.map Grid.ofRows
private theorem box27658_8_gram106_right_eq : splitChild? row27658Orientation.signs box27658_8_gram106_run0 0 0 1 7 (-85784143489685) true = box27658_8_gram106_right := by decide +kernel

private def box27658_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram106_left.bind (run row27658Orientation.signs 20 0x95409053b54095405310b384b0848073b28184715471437182715271807150714071437021707310))).map Grid.toRows)
private def box27658_8_gram107_run0 : Option (Grid 12) := box27658_8_gram107_run0Rows.map Grid.ofRows
private theorem box27658_8_gram107_run0_eq : (box27658_8_gram106_left.bind (run row27658Orientation.signs 20 0x95409053b54095405310b384b0848073b28184715471437182715271807150714071437021707310)) = box27658_8_gram107_run0 := by decide +kernel

private theorem box27658_8_gram107_run : box27658_8_gram106_left.bind (run row27658Orientation.signs 20 0x95409053b54095405310b384b0848073b28184715471437182715271807150714071437021707310) = box27658_8_gram107_run0 :=
  box27658_8_gram107_run0_eq

private def box27658_8_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram107_run0 0 0 0 7 (96228963610977) false).map Grid.toRows)
private def box27658_8_gram107_left : Option (Grid 12) := box27658_8_gram107_leftRows.map Grid.ofRows
private theorem box27658_8_gram107_left_eq : splitChild? row27658Orientation.signs box27658_8_gram107_run0 0 0 0 7 (96228963610977) false = box27658_8_gram107_left := by decide +kernel

private def box27658_8_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram107_run0 0 0 0 7 (96228963610977) true).map Grid.toRows)
private def box27658_8_gram107_right : Option (Grid 12) := box27658_8_gram107_rightRows.map Grid.ofRows
private theorem box27658_8_gram107_right_eq : splitChild? row27658Orientation.signs box27658_8_gram107_run0 0 0 0 7 (96228963610977) true = box27658_8_gram107_right := by decide +kernel

private def box27658_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram107_left.bind (run row27658Orientation.signs 28 0x8162615281325271862165ba86b9b62198708270b17098409740b540b296b284b08482738073925390536132427140715321327021707310))).map Grid.toRows)
private def box27658_8_gram108_run0 : Option (Grid 12) := box27658_8_gram108_run0Rows.map Grid.ofRows
private theorem box27658_8_gram108_run0_eq : (box27658_8_gram107_left.bind (run row27658Orientation.signs 28 0x8162615281325271862165ba86b9b62198708270b17098409740b540b296b284b08482738073925390536132427140715321327021707310)) = box27658_8_gram108_run0 := by decide +kernel

private theorem box27658_8_gram108_run : box27658_8_gram107_left.bind (run row27658Orientation.signs 28 0x8162615281325271862165ba86b9b62198708270b17098409740b540b296b284b08482738073925390536132427140715321327021707310) = box27658_8_gram108_run0 :=
  box27658_8_gram108_run0_eq

def box27658_8_gram108 : Tree 12 := .close 28 0x8162615281325271862165ba86b9b62198708270b17098409740b540b296b284b08482738073925390536132427140715321327021707310
private theorem box27658_8_gram108_checked : box27658_8_gram108.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram107_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram108_run (by decide +kernel)

private def box27658_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram107_right.bind (run row27658Orientation.signs 32 0x81626152813282618621615065ba86b96097b5a6b6a5653281325341b6219870827098409740b54065bab296b284b184b084b673827381738073925390537632613243715271427180715071407153213270b1702170b7407310))).map Grid.toRows)
private def box27658_8_gram109_run0 : Option (Grid 12) := box27658_8_gram109_run0Rows.map Grid.ofRows
private theorem box27658_8_gram109_run0_eq : (box27658_8_gram107_right.bind (run row27658Orientation.signs 32 0x81626152813282618621615065ba86b96097b5a6b6a5653281325341b6219870827098409740b54065bab296b284b184b084b673827381738073925390537632613243715271427180715071407153213270b1702170b7407310)) = box27658_8_gram109_run0 := by decide +kernel

private def box27658_8_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram109_run0.bind (run row27658Orientation.signs 13 0x81626152813282618621615065ba86b96097b5a6b6a565328132))).map Grid.toRows)
private def box27658_8_gram109_run32 : Option (Grid 12) := box27658_8_gram109_run32Rows.map Grid.ofRows
private theorem box27658_8_gram109_run32_eq : (box27658_8_gram109_run0.bind (run row27658Orientation.signs 13 0x81626152813282618621615065ba86b96097b5a6b6a565328132)) = box27658_8_gram109_run32 := by decide +kernel

private theorem box27658_8_gram109_run : box27658_8_gram107_right.bind (run row27658Orientation.signs 45 0x81626152813282618621615065ba86b96097b5a6b6a5653281325341b6219870827098409740b54065bab296b284b184b084b673827381738073925390537632613243715271427180715071407153213270b1702170b7407310) = box27658_8_gram109_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x81626152813282618621615065ba86b96097b5a6b6a5653281325341b6219870827098409740b54065bab296b284b184b084b673827381738073925390537632613243715271427180715071407153213270b1702170b7407310 box27658_8_gram109_run0_eq (box27658_8_gram109_run32_eq)

def box27658_8_gram109 : Tree 12 := .close 45 0x81626152813282618621615065ba86b96097b5a6b6a5653281325341b6219870827098409740b54065bab296b284b184b084b673827381738073925390537632613243715271427180715071407153213270b1702170b7407310
private theorem box27658_8_gram109_checked : box27658_8_gram109.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram107_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram109_run (by decide +kernel)

def box27658_8_gram107 : Tree 12 := .split 20 0x95409053b54095405310b384b0848073b28184715471437182715271807150714071437021707310 0 7 (96228963610977) box27658_8_gram108 box27658_8_gram109
private theorem box27658_8_gram107_checked : box27658_8_gram107.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram106_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram107_run box27658_8_gram107_left_eq box27658_8_gram107_right_eq box27658_8_gram108_checked box27658_8_gram109_checked

private def box27658_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram106_right.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a16581639253a1b2b182956263526152862165ba86b9b587b187b296a2659265615261328571b721b621612065bab2969265b18481936053b621987098409740954065bab2969053b6216197b296b284b18491749253b6908270b170b7409740b54095405310b084807360737632b28184715471827152714271807150714071327021707310))).map Grid.toRows)
private def box27658_8_gram110_run0 : Option (Grid 12) := box27658_8_gram110_run0Rows.map Grid.ofRows
private theorem box27658_8_gram110_run0_eq : (box27658_8_gram106_right.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a16581639253a1b2b182956263526152862165ba86b9b587b187b296a2659265615261328571b721b621612065bab2969265b18481936053b621987098409740954065bab2969053b6216197b296b284b18491749253b6908270b170b7409740b54095405310b084807360737632b28184715471827152714271807150714071327021707310)) = box27658_8_gram110_run0 := by decide +kernel

private def box27658_8_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram110_run0.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a16581639253a1b2b182956263526152862165ba86b9b587b187b296a2659265615261328571b721b621612065bab2969265b18481936053b621987098409740954065bab296))).map Grid.toRows)
private def box27658_8_gram110_run32 : Option (Grid 12) := box27658_8_gram110_run32Rows.map Grid.ofRows
private theorem box27658_8_gram110_run32_eq : (box27658_8_gram110_run0.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a16581639253a1b2b182956263526152862165ba86b9b587b187b296a2659265615261328571b721b621612065bab2969265b18481936053b621987098409740954065bab296)) = box27658_8_gram110_run32 := by decide +kernel

private def box27658_8_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram110_run32.bind (run row27658Orientation.signs 7 0x21b8b296b1a59265a16581639253))).map Grid.toRows)
private def box27658_8_gram110_run64 : Option (Grid 12) := box27658_8_gram110_run64Rows.map Grid.ofRows
private theorem box27658_8_gram110_run64_eq : (box27658_8_gram110_run32.bind (run row27658Orientation.signs 7 0x21b8b296b1a59265a16581639253)) = box27658_8_gram110_run64 := by decide +kernel

private theorem box27658_8_gram110_run : box27658_8_gram106_right.bind (run row27658Orientation.signs 71 0x21b8b296b1a59265a16581639253a1b2b182956263526152862165ba86b9b587b187b296a2659265615261328571b721b621612065bab2969265b18481936053b621987098409740954065bab2969053b6216197b296b284b18491749253b6908270b170b7409740b54095405310b084807360737632b28184715471827152714271807150714071327021707310) = box27658_8_gram110_run64 :=
  run_from_eq row27658Orientation.signs 32 39 0x21b8b296b1a59265a16581639253a1b2b182956263526152862165ba86b9b587b187b296a2659265615261328571b721b621612065bab2969265b18481936053b621987098409740954065bab2969053b6216197b296b284b18491749253b6908270b170b7409740b54095405310b084807360737632b28184715471827152714271807150714071327021707310 box27658_8_gram110_run0_eq (run_from_eq row27658Orientation.signs 32 7 0x21b8b296b1a59265a16581639253a1b2b182956263526152862165ba86b9b587b187b296a2659265615261328571b721b621612065bab2969265b18481936053b621987098409740954065bab296 box27658_8_gram110_run32_eq (box27658_8_gram110_run64_eq))

def box27658_8_gram110 : Tree 12 := .close 71 0x21b8b296b1a59265a16581639253a1b2b182956263526152862165ba86b9b587b187b296a2659265615261328571b721b621612065bab2969265b18481936053b621987098409740954065bab2969053b6216197b296b284b18491749253b6908270b170b7409740b54095405310b084807360737632b28184715471827152714271807150714071327021707310
private theorem box27658_8_gram110_checked : box27658_8_gram110.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram106_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram110_run (by decide +kernel)

def box27658_8_gram106 : Tree 12 := .split 15 0xb290b1702130b0845074b083807342534371407192703270974097307310 1 7 (-85784143489685) box27658_8_gram107 box27658_8_gram110
private theorem box27658_8_gram106_checked : box27658_8_gram106.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram105_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram106_run box27658_8_gram106_left_eq box27658_8_gram106_right_eq box27658_8_gram107_checked box27658_8_gram110_checked

private def box27658_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram105_right.bind (run row27658Orientation.signs 3 0x435080715071))).map Grid.toRows)
private def box27658_8_gram111_run0 : Option (Grid 12) := box27658_8_gram111_run0Rows.map Grid.ofRows
private theorem box27658_8_gram111_run0_eq : (box27658_8_gram105_right.bind (run row27658Orientation.signs 3 0x435080715071)) = box27658_8_gram111_run0 := by decide +kernel

private theorem box27658_8_gram111_run : box27658_8_gram105_right.bind (run row27658Orientation.signs 3 0x435080715071) = box27658_8_gram111_run0 :=
  box27658_8_gram111_run0_eq

private def box27658_8_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram111_run0 0 0 1 7 (-85784143489685) false).map Grid.toRows)
private def box27658_8_gram111_left : Option (Grid 12) := box27658_8_gram111_leftRows.map Grid.ofRows
private theorem box27658_8_gram111_left_eq : splitChild? row27658Orientation.signs box27658_8_gram111_run0 0 0 1 7 (-85784143489685) false = box27658_8_gram111_left := by decide +kernel

private def box27658_8_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram111_run0 0 0 1 7 (-85784143489685) true).map Grid.toRows)
private def box27658_8_gram111_right : Option (Grid 12) := box27658_8_gram111_rightRows.map Grid.ofRows
private theorem box27658_8_gram111_right_eq : splitChild? row27658Orientation.signs box27658_8_gram111_run0 0 0 1 7 (-85784143489685) true = box27658_8_gram111_right := by decide +kernel

private def box27658_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram111_left.bind (run row27658Orientation.signs 18 0xb184b193917497409053954042539053534140319540b384847154714371507132707310))).map Grid.toRows)
private def box27658_8_gram112_run0 : Option (Grid 12) := box27658_8_gram112_run0Rows.map Grid.ofRows
private theorem box27658_8_gram112_run0_eq : (box27658_8_gram111_left.bind (run row27658Orientation.signs 18 0xb184b193917497409053954042539053534140319540b384847154714371507132707310)) = box27658_8_gram112_run0 := by decide +kernel

private theorem box27658_8_gram112_run : box27658_8_gram111_left.bind (run row27658Orientation.signs 18 0xb184b193917497409053954042539053534140319540b384847154714371507132707310) = box27658_8_gram112_run0 :=
  box27658_8_gram112_run0_eq

private def box27658_8_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram112_run0 0 0 0 7 (107613260412959) false).map Grid.toRows)
private def box27658_8_gram112_left : Option (Grid 12) := box27658_8_gram112_leftRows.map Grid.ofRows
private theorem box27658_8_gram112_left_eq : splitChild? row27658Orientation.signs box27658_8_gram112_run0 0 0 0 7 (107613260412959) false = box27658_8_gram112_left := by decide +kernel

private def box27658_8_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram112_run0 0 0 0 7 (107613260412959) true).map Grid.toRows)
private def box27658_8_gram112_right : Option (Grid 12) := box27658_8_gram112_rightRows.map Grid.ofRows
private theorem box27658_8_gram112_right_eq : splitChild? row27658Orientation.signs box27658_8_gram112_run0 0 0 0 7 (107613260412959) true = box27658_8_gram112_right := by decide +kernel

private def box27658_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram112_left.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b5939562b352954065ba86b9b296b6a5b59392539053b6219840954065ba6197b296b6a5b2849174b593b67392539053863265326132b281827152714271507153418621b2909870827042702170b740974095402130b384b0845074b083617380739253867276324371407132707310))).map Grid.toRows)
private def box27658_8_gram113_run0 : Option (Grid 12) := box27658_8_gram113_run0Rows.map Grid.ofRows
private theorem box27658_8_gram113_run0_eq : (box27658_8_gram112_left.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b5939562b352954065ba86b9b296b6a5b59392539053b6219840954065ba6197b296b6a5b2849174b593b67392539053863265326132b281827152714271507153418621b2909870827042702170b740974095402130b384b0845074b083617380739253867276324371407132707310)) = box27658_8_gram113_run0 := by decide +kernel

private def box27658_8_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram113_run0.bind (run row27658Orientation.signs 28 0xb186b176b6a56175b5939562b352954065ba86b9b296b6a5b59392539053b6219840954065ba6197b296b6a5b2849174b593b67392539053))).map Grid.toRows)
private def box27658_8_gram113_run32 : Option (Grid 12) := box27658_8_gram113_run32Rows.map Grid.ofRows
private theorem box27658_8_gram113_run32_eq : (box27658_8_gram113_run0.bind (run row27658Orientation.signs 28 0xb186b176b6a56175b5939562b352954065ba86b9b296b6a5b59392539053b6219840954065ba6197b296b6a5b2849174b593b67392539053)) = box27658_8_gram113_run32 := by decide +kernel

private theorem box27658_8_gram113_run : box27658_8_gram112_left.bind (run row27658Orientation.signs 60 0xb186b176b6a56175b5939562b352954065ba86b9b296b6a5b59392539053b6219840954065ba6197b296b6a5b2849174b593b67392539053863265326132b281827152714271507153418621b2909870827042702170b740974095402130b384b0845074b083617380739253867276324371407132707310) = box27658_8_gram113_run32 :=
  run_from_eq row27658Orientation.signs 32 28 0xb186b176b6a56175b5939562b352954065ba86b9b296b6a5b59392539053b6219840954065ba6197b296b6a5b2849174b593b67392539053863265326132b281827152714271507153418621b2909870827042702170b740974095402130b384b0845074b083617380739253867276324371407132707310 box27658_8_gram113_run0_eq (box27658_8_gram113_run32_eq)

def box27658_8_gram113 : Tree 12 := .close 60 0xb186b176b6a56175b5939562b352954065ba86b9b296b6a5b59392539053b6219840954065ba6197b296b6a5b2849174b593b67392539053863265326132b281827152714271507153418621b2909870827042702170b740974095402130b384b0845074b083617380739253867276324371407132707310
private theorem box27658_8_gram113_checked : box27658_8_gram113.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram112_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram113_run (by decide +kernel)

private def box27658_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram112_right.bind (run row27658Orientation.signs 22 0x65bab69565bab69565bab59395409053653250319540527390535341504140319540b3844371507132707310))).map Grid.toRows)
private def box27658_8_gram114_run0 : Option (Grid 12) := box27658_8_gram114_run0Rows.map Grid.ofRows
private theorem box27658_8_gram114_run0_eq : (box27658_8_gram112_right.bind (run row27658Orientation.signs 22 0x65bab69565bab69565bab59395409053653250319540527390535341504140319540b3844371507132707310)) = box27658_8_gram114_run0 := by decide +kernel

private theorem box27658_8_gram114_run : box27658_8_gram112_right.bind (run row27658Orientation.signs 22 0x65bab69565bab69565bab59395409053653250319540527390535341504140319540b3844371507132707310) = box27658_8_gram114_run0 :=
  box27658_8_gram114_run0_eq

private def box27658_8_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram114_run0 0 0 1 7 (-88672921175667) false).map Grid.toRows)
private def box27658_8_gram114_left : Option (Grid 12) := box27658_8_gram114_leftRows.map Grid.ofRows
private theorem box27658_8_gram114_left_eq : splitChild? row27658Orientation.signs box27658_8_gram114_run0 0 0 1 7 (-88672921175667) false = box27658_8_gram114_left := by decide +kernel

private def box27658_8_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram114_run0 0 0 1 7 (-88672921175667) true).map Grid.toRows)
private def box27658_8_gram114_right : Option (Grid 12) := box27658_8_gram114_rightRows.map Grid.ofRows
private theorem box27658_8_gram114_right_eq : splitChild? row27658Orientation.signs box27658_8_gram114_run0 0 0 1 7 (-88672921175667) true = box27658_8_gram114_right := by decide +kernel

private def box27658_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram114_left.bind (run row27658Orientation.signs 23 0x635265bab5a6b6a5b695b593527365325341954065bab695b3846573527390537632547143715071407132707310))).map Grid.toRows)
private def box27658_8_gram115_run0 : Option (Grid 12) := box27658_8_gram115_run0Rows.map Grid.ofRows
private theorem box27658_8_gram115_run0_eq : (box27658_8_gram114_left.bind (run row27658Orientation.signs 23 0x635265bab5a6b6a5b695b593527365325341954065bab695b3846573527390537632547143715071407132707310)) = box27658_8_gram115_run0 := by decide +kernel

private theorem box27658_8_gram115_run : box27658_8_gram114_left.bind (run row27658Orientation.signs 23 0x635265bab5a6b6a5b695b593527365325341954065bab695b3846573527390537632547143715071407132707310) = box27658_8_gram115_run0 :=
  box27658_8_gram115_run0_eq

def box27658_8_gram115 : Tree 12 := .close 23 0x635265bab5a6b6a5b695b593527365325341954065bab695b3846573527390537632547143715071407132707310
private theorem box27658_8_gram115_checked : box27658_8_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram114_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram115_run (by decide +kernel)

private def box27658_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram114_right.bind (run row27658Orientation.signs 28 0x9653956263525271927021709740954065bab6a5b6952174b59390536532534142709540b384507452739053547143715071407132707310))).map Grid.toRows)
private def box27658_8_gram116_run0 : Option (Grid 12) := box27658_8_gram116_run0Rows.map Grid.ofRows
private theorem box27658_8_gram116_run0_eq : (box27658_8_gram114_right.bind (run row27658Orientation.signs 28 0x9653956263525271927021709740954065bab6a5b6952174b59390536532534142709540b384507452739053547143715071407132707310)) = box27658_8_gram116_run0 := by decide +kernel

private theorem box27658_8_gram116_run : box27658_8_gram114_right.bind (run row27658Orientation.signs 28 0x9653956263525271927021709740954065bab6a5b6952174b59390536532534142709540b384507452739053547143715071407132707310) = box27658_8_gram116_run0 :=
  box27658_8_gram116_run0_eq

def box27658_8_gram116 : Tree 12 := .close 28 0x9653956263525271927021709740954065bab6a5b6952174b59390536532534142709540b384507452739053547143715071407132707310
private theorem box27658_8_gram116_checked : box27658_8_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram114_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram116_run (by decide +kernel)

def box27658_8_gram114 : Tree 12 := .split 22 0x65bab69565bab69565bab59395409053653250319540527390535341504140319540b3844371507132707310 1 7 (-88672921175667) box27658_8_gram115 box27658_8_gram116
private theorem box27658_8_gram114_checked : box27658_8_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram112_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram114_run box27658_8_gram114_left_eq box27658_8_gram114_right_eq box27658_8_gram115_checked box27658_8_gram116_checked

def box27658_8_gram112 : Tree 12 := .split 18 0xb184b193917497409053954042539053534140319540b384847154714371507132707310 0 7 (107613260412959) box27658_8_gram113 box27658_8_gram114
private theorem box27658_8_gram112_checked : box27658_8_gram112.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram111_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram112_run box27658_8_gram112_left_eq box27658_8_gram112_right_eq box27658_8_gram113_checked box27658_8_gram114_checked

private def box27658_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram111_right.bind (run row27658Orientation.signs 26 0x9174b193974090539540905395402174905342709540b0845074407153414031b384b08380734253847154714371507132707310))).map Grid.toRows)
private def box27658_8_gram117_run0 : Option (Grid 12) := box27658_8_gram117_run0Rows.map Grid.ofRows
private theorem box27658_8_gram117_run0_eq : (box27658_8_gram111_right.bind (run row27658Orientation.signs 26 0x9174b193974090539540905395402174905342709540b0845074407153414031b384b08380734253847154714371507132707310)) = box27658_8_gram117_run0 := by decide +kernel

private theorem box27658_8_gram117_run : box27658_8_gram111_right.bind (run row27658Orientation.signs 26 0x9174b193974090539540905395402174905342709540b0845074407153414031b384b08380734253847154714371507132707310) = box27658_8_gram117_run0 :=
  box27658_8_gram117_run0_eq

private def box27658_8_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram117_run0 0 0 0 7 (107613260412959) false).map Grid.toRows)
private def box27658_8_gram117_left : Option (Grid 12) := box27658_8_gram117_leftRows.map Grid.ofRows
private theorem box27658_8_gram117_left_eq : splitChild? row27658Orientation.signs box27658_8_gram117_run0 0 0 0 7 (107613260412959) false = box27658_8_gram117_left := by decide +kernel

private def box27658_8_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram117_run0 0 0 0 7 (107613260412959) true).map Grid.toRows)
private def box27658_8_gram117_right : Option (Grid 12) := box27658_8_gram117_rightRows.map Grid.ofRows
private theorem box27658_8_gram117_right_eq : splitChild? row27658Orientation.signs box27658_8_gram117_run0 0 0 0 7 (107613260412959) true = box27658_8_gram117_right := by decide +kernel

private def box27658_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram117_left.bind (run row27658Orientation.signs 32 0x659395636352954065ba90535341b621b5409540b296b284b184b084b19382738173807392536132b2814371827152714271507140715321b2909270427032709170217097407310))).map Grid.toRows)
private def box27658_8_gram118_run0 : Option (Grid 12) := box27658_8_gram118_run0Rows.map Grid.ofRows
private theorem box27658_8_gram118_run0_eq : (box27658_8_gram117_left.bind (run row27658Orientation.signs 32 0x659395636352954065ba90535341b621b5409540b296b284b184b084b19382738173807392536132b2814371827152714271507140715321b2909270427032709170217097407310)) = box27658_8_gram118_run0 := by decide +kernel

private def box27658_8_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram118_run0.bind (run row27658Orientation.signs 4 0x6593956363529540))).map Grid.toRows)
private def box27658_8_gram118_run32 : Option (Grid 12) := box27658_8_gram118_run32Rows.map Grid.ofRows
private theorem box27658_8_gram118_run32_eq : (box27658_8_gram118_run0.bind (run row27658Orientation.signs 4 0x6593956363529540)) = box27658_8_gram118_run32 := by decide +kernel

private theorem box27658_8_gram118_run : box27658_8_gram117_left.bind (run row27658Orientation.signs 36 0x659395636352954065ba90535341b621b5409540b296b284b184b084b19382738173807392536132b2814371827152714271507140715321b2909270427032709170217097407310) = box27658_8_gram118_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x659395636352954065ba90535341b621b5409540b296b284b184b084b19382738173807392536132b2814371827152714271507140715321b2909270427032709170217097407310 box27658_8_gram118_run0_eq (box27658_8_gram118_run32_eq)

def box27658_8_gram118 : Tree 12 := .close 36 0x659395636352954065ba90535341b621b5409540b296b284b184b084b19382738173807392536132b2814371827152714271507140715321b2909270427032709170217097407310
private theorem box27658_8_gram118_checked : box27658_8_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram117_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram118_run (by decide +kernel)

private def box27658_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram117_right.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593867395626352b32192709740954065ba86b9b296b6a5b5939053b62198709840954065ba6197b296b284b1849174b193b67392539053863265325071534186704270b7409740b54095406097b384b08450748073905386727632b281437182715271807150714071b2909270327021707310))).map Grid.toRows)
private def box27658_8_gram119_run0 : Option (Grid 12) := box27658_8_gram119_run0Rows.map Grid.ofRows
private theorem box27658_8_gram119_run0_eq : (box27658_8_gram117_right.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593867395626352b32192709740954065ba86b9b296b6a5b5939053b62198709840954065ba6197b296b284b1849174b193b67392539053863265325071534186704270b7409740b54095406097b384b08450748073905386727632b281437182715271807150714071b2909270327021707310)) = box27658_8_gram119_run0 := by decide +kernel

private def box27658_8_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram119_run0.bind (run row27658Orientation.signs 30 0xb186b176b6a56175b593867395626352b32192709740954065ba86b9b296b6a5b5939053b62198709840954065ba6197b296b284b1849174b193b673))).map Grid.toRows)
private def box27658_8_gram119_run32 : Option (Grid 12) := box27658_8_gram119_run32Rows.map Grid.ofRows
private theorem box27658_8_gram119_run32_eq : (box27658_8_gram119_run0.bind (run row27658Orientation.signs 30 0xb186b176b6a56175b593867395626352b32192709740954065ba86b9b296b6a5b5939053b62198709840954065ba6197b296b284b1849174b193b673)) = box27658_8_gram119_run32 := by decide +kernel

private theorem box27658_8_gram119_run : box27658_8_gram117_right.bind (run row27658Orientation.signs 62 0xb186b176b6a56175b593867395626352b32192709740954065ba86b9b296b6a5b5939053b62198709840954065ba6197b296b284b1849174b193b67392539053863265325071534186704270b7409740b54095406097b384b08450748073905386727632b281437182715271807150714071b2909270327021707310) = box27658_8_gram119_run32 :=
  run_from_eq row27658Orientation.signs 32 30 0xb186b176b6a56175b593867395626352b32192709740954065ba86b9b296b6a5b5939053b62198709840954065ba6197b296b284b1849174b193b67392539053863265325071534186704270b7409740b54095406097b384b08450748073905386727632b281437182715271807150714071b2909270327021707310 box27658_8_gram119_run0_eq (box27658_8_gram119_run32_eq)

def box27658_8_gram119 : Tree 12 := .close 62 0xb186b176b6a56175b593867395626352b32192709740954065ba86b9b296b6a5b5939053b62198709840954065ba6197b296b284b1849174b193b67392539053863265325071534186704270b7409740b54095406097b384b08450748073905386727632b281437182715271807150714071b2909270327021707310
private theorem box27658_8_gram119_checked : box27658_8_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram117_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram119_run (by decide +kernel)

def box27658_8_gram117 : Tree 12 := .split 26 0x9174b193974090539540905395402174905342709540b0845074407153414031b384b08380734253847154714371507132707310 0 7 (107613260412959) box27658_8_gram118 box27658_8_gram119
private theorem box27658_8_gram117_checked : box27658_8_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram111_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram117_run box27658_8_gram117_left_eq box27658_8_gram117_right_eq box27658_8_gram118_checked box27658_8_gram119_checked

def box27658_8_gram111 : Tree 12 := .split 3 0x435080715071 1 7 (-85784143489685) box27658_8_gram112 box27658_8_gram117
private theorem box27658_8_gram111_checked : box27658_8_gram111.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram105_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram111_run box27658_8_gram111_left_eq box27658_8_gram111_right_eq box27658_8_gram112_checked box27658_8_gram117_checked

def box27658_8_gram105 : Tree 12 := .split 5 0xb3849753435095405471 0 7 (101921112011968) box27658_8_gram106 box27658_8_gram111
theorem box27658_8_gram105_checked : box27658_8_gram105.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram104_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram105_run box27658_8_gram105_left_eq box27658_8_gram105_right_eq box27658_8_gram106_checked box27658_8_gram111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

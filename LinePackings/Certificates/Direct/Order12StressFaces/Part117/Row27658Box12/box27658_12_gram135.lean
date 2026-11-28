module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

/-! # Gram checks for row 27658 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram134_left.bind (run row27658Orientation.signs 3 0x765343505071))).map Grid.toRows)
private def box27658_12_gram135_run0 : Option (Grid 12) := box27658_12_gram135_run0Rows.map Grid.ofRows
private theorem box27658_12_gram135_run0_eq : (box27658_12_gram134_left.bind (run row27658Orientation.signs 3 0x765343505071)) = box27658_12_gram135_run0 := by decide +kernel

private theorem box27658_12_gram135_run : box27658_12_gram134_left.bind (run row27658Orientation.signs 3 0x765343505071) = box27658_12_gram135_run0 :=
  box27658_12_gram135_run0_eq

private def box27658_12_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram135_run0 0 0 0 7 (102827631686452) false).map Grid.toRows)
private def box27658_12_gram135_left : Option (Grid 12) := box27658_12_gram135_leftRows.map Grid.ofRows
private theorem box27658_12_gram135_left_eq : splitChild? row27658Orientation.signs box27658_12_gram135_run0 0 0 0 7 (102827631686452) false = box27658_12_gram135_left := by decide +kernel

private def box27658_12_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram135_run0 0 0 0 7 (102827631686452) true).map Grid.toRows)
private def box27658_12_gram135_right : Option (Grid 12) := box27658_12_gram135_rightRows.map Grid.ofRows
private theorem box27658_12_gram135_right_eq : splitChild? row27658Orientation.signs box27658_12_gram135_run0 0 0 0 7 (102827631686452) true = box27658_12_gram135_right := by decide +kernel

private def box27658_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram135_left.bind (run row27658Orientation.signs 4 0x4251213032707310))).map Grid.toRows)
private def box27658_12_gram136_run0 : Option (Grid 12) := box27658_12_gram136_run0Rows.map Grid.ofRows
private theorem box27658_12_gram136_run0_eq : (box27658_12_gram135_left.bind (run row27658Orientation.signs 4 0x4251213032707310)) = box27658_12_gram136_run0 := by decide +kernel

private theorem box27658_12_gram136_run : box27658_12_gram135_left.bind (run row27658Orientation.signs 4 0x4251213032707310) = box27658_12_gram136_run0 :=
  box27658_12_gram136_run0_eq

private def box27658_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram136_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27658_12_gram136_left : Option (Grid 12) := box27658_12_gram136_leftRows.map Grid.ofRows
private theorem box27658_12_gram136_left_eq : splitChild? row27658Orientation.signs box27658_12_gram136_run0 0 0 1 7 (-87463589881359) false = box27658_12_gram136_left := by decide +kernel

private def box27658_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram136_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27658_12_gram136_right : Option (Grid 12) := box27658_12_gram136_rightRows.map Grid.ofRows
private theorem box27658_12_gram136_right_eq : splitChild? row27658Orientation.signs box27658_12_gram136_run0 0 0 1 7 (-87463589881359) true = box27658_12_gram136_right := by decide +kernel

private def box27658_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram136_left.bind (run row27658Orientation.signs 28 0xb184b193917591749740954090539540b3849053534143509540b283905350719540b3845074847154714371827180715071407121707310))).map Grid.toRows)
private def box27658_12_gram137_run0 : Option (Grid 12) := box27658_12_gram137_run0Rows.map Grid.ofRows
private theorem box27658_12_gram137_run0_eq : (box27658_12_gram136_left.bind (run row27658Orientation.signs 28 0xb184b193917591749740954090539540b3849053534143509540b283905350719540b3845074847154714371827180715071407121707310)) = box27658_12_gram137_run0 := by decide +kernel

private theorem box27658_12_gram137_run : box27658_12_gram136_left.bind (run row27658Orientation.signs 28 0xb184b193917591749740954090539540b3849053534143509540b283905350719540b3845074847154714371827180715071407121707310) = box27658_12_gram137_run0 :=
  box27658_12_gram137_run0_eq

private def box27658_12_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram137_run0 0 0 0 7 (97381955243452) false).map Grid.toRows)
private def box27658_12_gram137_left : Option (Grid 12) := box27658_12_gram137_leftRows.map Grid.ofRows
private theorem box27658_12_gram137_left_eq : splitChild? row27658Orientation.signs box27658_12_gram137_run0 0 0 0 7 (97381955243452) false = box27658_12_gram137_left := by decide +kernel

private def box27658_12_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram137_run0 0 0 0 7 (97381955243452) true).map Grid.toRows)
private def box27658_12_gram137_right : Option (Grid 12) := box27658_12_gram137_rightRows.map Grid.ofRows
private theorem box27658_12_gram137_right_eq : splitChild? row27658Orientation.signs box27658_12_gram137_run0 0 0 0 7 (97381955243452) true = box27658_12_gram137_right := by decide +kernel

private def box27658_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram137_left.bind (run row27658Orientation.signs 32 0xb2a5a265b593659395636352b32165bab296b593b621b3219540b296b284b184925390535341b6218470827095408130b296b2848273807392536132b28143715271427150714071327021707310))).map Grid.toRows)
private def box27658_12_gram138_run0 : Option (Grid 12) := box27658_12_gram138_run0Rows.map Grid.ofRows
private theorem box27658_12_gram138_run0_eq : (box27658_12_gram137_left.bind (run row27658Orientation.signs 32 0xb2a5a265b593659395636352b32165bab296b593b621b3219540b296b284b184925390535341b6218470827095408130b296b2848273807392536132b28143715271427150714071327021707310)) = box27658_12_gram138_run0 := by decide +kernel

private def box27658_12_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram138_run0.bind (run row27658Orientation.signs 7 0xb2a5a265b593659395636352b321))).map Grid.toRows)
private def box27658_12_gram138_run32 : Option (Grid 12) := box27658_12_gram138_run32Rows.map Grid.ofRows
private theorem box27658_12_gram138_run32_eq : (box27658_12_gram138_run0.bind (run row27658Orientation.signs 7 0xb2a5a265b593659395636352b321)) = box27658_12_gram138_run32 := by decide +kernel

private theorem box27658_12_gram138_run : box27658_12_gram137_left.bind (run row27658Orientation.signs 39 0xb2a5a265b593659395636352b32165bab296b593b621b3219540b296b284b184925390535341b6218470827095408130b296b2848273807392536132b28143715271427150714071327021707310) = box27658_12_gram138_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0xb2a5a265b593659395636352b32165bab296b593b621b3219540b296b284b184925390535341b6218470827095408130b296b2848273807392536132b28143715271427150714071327021707310 box27658_12_gram138_run0_eq (box27658_12_gram138_run32_eq)

def box27658_12_gram138 : Tree 12 := .close 39 0xb2a5a265b593659395636352b32165bab296b593b621b3219540b296b284b184925390535341b6218470827095408130b296b2848273807392536132b28143715271427150714071327021707310
private theorem box27658_12_gram138_checked : box27658_12_gram138.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram137_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram138_run (by decide +kernel)

private def box27658_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram137_right.bind (run row27658Orientation.signs 32 0x95636352954065bab5a66395b59390539562b621b32192709740954065bab296b6a59265b19390536152b62165bab2969174b593b19392536152b62192709740954065bab2969174b593b19392539053b621927097409540b2969174b19392539053b621927097409540b296b28491749253905365325341b621427097409540b296b384b284925390536132b281437182715271427150714071327021707310))).map Grid.toRows)
private def box27658_12_gram139_run0 : Option (Grid 12) := box27658_12_gram139_run0Rows.map Grid.ofRows
private theorem box27658_12_gram139_run0_eq : (box27658_12_gram137_right.bind (run row27658Orientation.signs 32 0x95636352954065bab5a66395b59390539562b621b32192709740954065bab296b6a59265b19390536152b62165bab2969174b593b19392536152b62192709740954065bab2969174b593b19392539053b621927097409540b2969174b19392539053b621927097409540b296b28491749253905365325341b621427097409540b296b384b284925390536132b281437182715271427150714071327021707310)) = box27658_12_gram139_run0 := by decide +kernel

private def box27658_12_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram139_run0.bind (run row27658Orientation.signs 32 0x95636352954065bab5a66395b59390539562b621b32192709740954065bab296b6a59265b19390536152b62165bab2969174b593b19392536152b62192709740954065bab2969174b593b19392539053b621927097409540b2969174b1939253))).map Grid.toRows)
private def box27658_12_gram139_run32 : Option (Grid 12) := box27658_12_gram139_run32Rows.map Grid.ofRows
private theorem box27658_12_gram139_run32_eq : (box27658_12_gram139_run0.bind (run row27658Orientation.signs 32 0x95636352954065bab5a66395b59390539562b621b32192709740954065bab296b6a59265b19390536152b62165bab2969174b593b19392536152b62192709740954065bab2969174b593b19392539053b621927097409540b2969174b1939253)) = box27658_12_gram139_run32 := by decide +kernel

private def box27658_12_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram139_run32.bind (run row27658Orientation.signs 16 0x95636352954065bab5a66395b59390539562b621b32192709740954065bab296))).map Grid.toRows)
private def box27658_12_gram139_run64 : Option (Grid 12) := box27658_12_gram139_run64Rows.map Grid.ofRows
private theorem box27658_12_gram139_run64_eq : (box27658_12_gram139_run32.bind (run row27658Orientation.signs 16 0x95636352954065bab5a66395b59390539562b621b32192709740954065bab296)) = box27658_12_gram139_run64 := by decide +kernel

private theorem box27658_12_gram139_run : box27658_12_gram137_right.bind (run row27658Orientation.signs 80 0x95636352954065bab5a66395b59390539562b621b32192709740954065bab296b6a59265b19390536152b62165bab2969174b593b19392536152b62192709740954065bab2969174b593b19392539053b621927097409540b2969174b19392539053b621927097409540b296b28491749253905365325341b621427097409540b296b384b284925390536132b281437182715271427150714071327021707310) = box27658_12_gram139_run64 :=
  run_from_eq row27658Orientation.signs 32 48 0x95636352954065bab5a66395b59390539562b621b32192709740954065bab296b6a59265b19390536152b62165bab2969174b593b19392536152b62192709740954065bab2969174b593b19392539053b621927097409540b2969174b19392539053b621927097409540b296b28491749253905365325341b621427097409540b296b384b284925390536132b281437182715271427150714071327021707310 box27658_12_gram139_run0_eq (run_from_eq row27658Orientation.signs 32 16 0x95636352954065bab5a66395b59390539562b621b32192709740954065bab296b6a59265b19390536152b62165bab2969174b593b19392536152b62192709740954065bab2969174b593b19392539053b621927097409540b2969174b1939253 box27658_12_gram139_run32_eq (box27658_12_gram139_run64_eq))

def box27658_12_gram139 : Tree 12 := .close 80 0x95636352954065bab5a66395b59390539562b621b32192709740954065bab296b6a59265b19390536152b62165bab2969174b593b19392536152b62192709740954065bab2969174b593b19392539053b621927097409540b2969174b19392539053b621927097409540b296b28491749253905365325341b621427097409540b296b384b284925390536132b281437182715271427150714071327021707310
private theorem box27658_12_gram139_checked : box27658_12_gram139.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram137_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram139_run (by decide +kernel)

def box27658_12_gram137 : Tree 12 := .split 28 0xb184b193917591749740954090539540b3849053534143509540b283905350719540b3845074847154714371827180715071407121707310 0 7 (97381955243452) box27658_12_gram138 box27658_12_gram139
private theorem box27658_12_gram137_checked : box27658_12_gram137.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram136_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram137_run box27658_12_gram137_left_eq box27658_12_gram137_right_eq box27658_12_gram138_checked box27658_12_gram139_checked

private def box27658_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram136_right.bind (run row27658Orientation.signs 20 0x9540b3845071b290b1704350b184b0845074b0838073807284715471827152715071407121707310))).map Grid.toRows)
private def box27658_12_gram140_run0 : Option (Grid 12) := box27658_12_gram140_run0Rows.map Grid.ofRows
private theorem box27658_12_gram140_run0_eq : (box27658_12_gram136_right.bind (run row27658Orientation.signs 20 0x9540b3845071b290b1704350b184b0845074b0838073807284715471827152715071407121707310)) = box27658_12_gram140_run0 := by decide +kernel

private theorem box27658_12_gram140_run : box27658_12_gram136_right.bind (run row27658Orientation.signs 20 0x9540b3845071b290b1704350b184b0845074b0838073807284715471827152715071407121707310) = box27658_12_gram140_run0 :=
  box27658_12_gram140_run0_eq

private def box27658_12_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram140_run0 0 0 0 7 (97381955243452) false).map Grid.toRows)
private def box27658_12_gram140_left : Option (Grid 12) := box27658_12_gram140_leftRows.map Grid.ofRows
private theorem box27658_12_gram140_left_eq : splitChild? row27658Orientation.signs box27658_12_gram140_run0 0 0 0 7 (97381955243452) false = box27658_12_gram140_left := by decide +kernel

private def box27658_12_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram140_run0 0 0 0 7 (97381955243452) true).map Grid.toRows)
private def box27658_12_gram140_right : Option (Grid 12) := box27658_12_gram140_rightRows.map Grid.ofRows
private theorem box27658_12_gram140_right_eq : splitChild? row27658Orientation.signs box27658_12_gram140_run0 0 0 0 7 (97381955243452) true = box27658_12_gram140_right := by decide +kernel

private def box27658_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram140_left.bind (run row27658Orientation.signs 32 0x807484b2b482807282b1b281b296b18492538132b6215321847082704270b1709540b296b284b0848273807392539053b643647276326132b281437152714271507140715321327021707310))).map Grid.toRows)
private def box27658_12_gram141_run0 : Option (Grid 12) := box27658_12_gram141_run0Rows.map Grid.ofRows
private theorem box27658_12_gram141_run0_eq : (box27658_12_gram140_left.bind (run row27658Orientation.signs 32 0x807484b2b482807282b1b281b296b18492538132b6215321847082704270b1709540b296b284b0848273807392539053b643647276326132b281437152714271507140715321327021707310)) = box27658_12_gram141_run0 := by decide +kernel

private def box27658_12_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram141_run0.bind (run row27658Orientation.signs 6 0x807484b2b482807282b1b281))).map Grid.toRows)
private def box27658_12_gram141_run32 : Option (Grid 12) := box27658_12_gram141_run32Rows.map Grid.ofRows
private theorem box27658_12_gram141_run32_eq : (box27658_12_gram141_run0.bind (run row27658Orientation.signs 6 0x807484b2b482807282b1b281)) = box27658_12_gram141_run32 := by decide +kernel

private theorem box27658_12_gram141_run : box27658_12_gram140_left.bind (run row27658Orientation.signs 38 0x807484b2b482807282b1b281b296b18492538132b6215321847082704270b1709540b296b284b0848273807392539053b643647276326132b281437152714271507140715321327021707310) = box27658_12_gram141_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0x807484b2b482807282b1b281b296b18492538132b6215321847082704270b1709540b296b284b0848273807392539053b643647276326132b281437152714271507140715321327021707310 box27658_12_gram141_run0_eq (box27658_12_gram141_run32_eq)

def box27658_12_gram141 : Tree 12 := .close 38 0x807484b2b482807282b1b281b296b18492538132b6215321847082704270b1709540b296b284b0848273807392539053b643647276326132b281437152714271507140715321327021707310
private theorem box27658_12_gram141_checked : box27658_12_gram141.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram140_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram141_run (by decide +kernel)

private def box27658_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram140_right.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a59265a165b593b683816392539562635261528621b321954065ba86b9b5a6b296b59390536152b621b321954065bab296b284b184b68392539053b6426532b2818471862153219870647082704270b17098409740b5409540813064976097b296b384b084b67386738073925390537632613243715271807150714071532132702170b74097407310))).map Grid.toRows)
private def box27658_12_gram142_run0 : Option (Grid 12) := box27658_12_gram142_run0Rows.map Grid.ofRows
private theorem box27658_12_gram142_run0_eq : (box27658_12_gram140_right.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a59265a165b593b683816392539562635261528621b321954065ba86b9b5a6b296b59390536152b621b321954065bab296b284b184b68392539053b6426532b2818471862153219870647082704270b17098409740b5409540813064976097b296b384b084b67386738073925390537632613243715271807150714071532132702170b74097407310)) = box27658_12_gram142_run0 := by decide +kernel

private def box27658_12_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram142_run0.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a59265a165b593b683816392539562635261528621b321954065ba86b9b5a6b296b59390536152b621b321954065bab296b284b184b68392539053b6426532b2818471862153219870))).map Grid.toRows)
private def box27658_12_gram142_run32 : Option (Grid 12) := box27658_12_gram142_run32Rows.map Grid.ofRows
private theorem box27658_12_gram142_run32_eq : (box27658_12_gram142_run0.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a59265a165b593b683816392539562635261528621b321954065ba86b9b5a6b296b59390536152b621b321954065bab296b284b184b68392539053b6426532b2818471862153219870)) = box27658_12_gram142_run32 := by decide +kernel

private def box27658_12_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram142_run32.bind (run row27658Orientation.signs 8 0x21b8b1a6b296b6a59265a165b593b683))).map Grid.toRows)
private def box27658_12_gram142_run64 : Option (Grid 12) := box27658_12_gram142_run64Rows.map Grid.ofRows
private theorem box27658_12_gram142_run64_eq : (box27658_12_gram142_run32.bind (run row27658Orientation.signs 8 0x21b8b1a6b296b6a59265a165b593b683)) = box27658_12_gram142_run64 := by decide +kernel

private theorem box27658_12_gram142_run : box27658_12_gram140_right.bind (run row27658Orientation.signs 72 0x21b8b1a6b296b6a59265a165b593b683816392539562635261528621b321954065ba86b9b5a6b296b59390536152b621b321954065bab296b284b184b68392539053b6426532b2818471862153219870647082704270b17098409740b5409540813064976097b296b384b084b67386738073925390537632613243715271807150714071532132702170b74097407310) = box27658_12_gram142_run64 :=
  run_from_eq row27658Orientation.signs 32 40 0x21b8b1a6b296b6a59265a165b593b683816392539562635261528621b321954065ba86b9b5a6b296b59390536152b621b321954065bab296b284b184b68392539053b6426532b2818471862153219870647082704270b17098409740b5409540813064976097b296b384b084b67386738073925390537632613243715271807150714071532132702170b74097407310 box27658_12_gram142_run0_eq (run_from_eq row27658Orientation.signs 32 8 0x21b8b1a6b296b6a59265a165b593b683816392539562635261528621b321954065ba86b9b5a6b296b59390536152b621b321954065bab296b284b184b68392539053b6426532b2818471862153219870 box27658_12_gram142_run32_eq (box27658_12_gram142_run64_eq))

def box27658_12_gram142 : Tree 12 := .close 72 0x21b8b1a6b296b6a59265a165b593b683816392539562635261528621b321954065ba86b9b5a6b296b59390536152b621b321954065bab296b284b184b68392539053b6426532b2818471862153219870647082704270b17098409740b5409540813064976097b296b384b084b67386738073925390537632613243715271807150714071532132702170b74097407310
private theorem box27658_12_gram142_checked : box27658_12_gram142.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram140_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram142_run (by decide +kernel)

def box27658_12_gram140 : Tree 12 := .split 20 0x9540b3845071b290b1704350b184b0845074b0838073807284715471827152715071407121707310 0 7 (97381955243452) box27658_12_gram141 box27658_12_gram142
private theorem box27658_12_gram140_checked : box27658_12_gram140.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram136_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram140_run box27658_12_gram140_left_eq box27658_12_gram140_right_eq box27658_12_gram141_checked box27658_12_gram142_checked

def box27658_12_gram136 : Tree 12 := .split 4 0x4251213032707310 1 7 (-87463589881359) box27658_12_gram137 box27658_12_gram140
private theorem box27658_12_gram136_checked : box27658_12_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram135_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram136_run box27658_12_gram136_left_eq box27658_12_gram136_right_eq box27658_12_gram137_checked box27658_12_gram140_checked

private def box27658_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram135_right.bind (run row27658Orientation.signs 3 0x807132707310))).map Grid.toRows)
private def box27658_12_gram143_run0 : Option (Grid 12) := box27658_12_gram143_run0Rows.map Grid.ofRows
private theorem box27658_12_gram143_run0_eq : (box27658_12_gram135_right.bind (run row27658Orientation.signs 3 0x807132707310)) = box27658_12_gram143_run0 := by decide +kernel

private theorem box27658_12_gram143_run : box27658_12_gram135_right.bind (run row27658Orientation.signs 3 0x807132707310) = box27658_12_gram143_run0 :=
  box27658_12_gram143_run0_eq

private def box27658_12_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram143_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27658_12_gram143_left : Option (Grid 12) := box27658_12_gram143_leftRows.map Grid.ofRows
private theorem box27658_12_gram143_left_eq : splitChild? row27658Orientation.signs box27658_12_gram143_run0 0 0 1 7 (-87463589881359) false = box27658_12_gram143_left := by decide +kernel

private def box27658_12_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram143_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27658_12_gram143_right : Option (Grid 12) := box27658_12_gram143_rightRows.map Grid.ofRows
private theorem box27658_12_gram143_right_eq : splitChild? row27658Orientation.signs box27658_12_gram143_run0 0 0 1 7 (-87463589881359) true = box27658_12_gram143_right := by decide +kernel

private def box27658_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram143_left.bind (run row27658Orientation.signs 12 0x954090539540905353415041403195405471437150717310))).map Grid.toRows)
private def box27658_12_gram144_run0 : Option (Grid 12) := box27658_12_gram144_run0Rows.map Grid.ofRows
private theorem box27658_12_gram144_run0_eq : (box27658_12_gram143_left.bind (run row27658Orientation.signs 12 0x954090539540905353415041403195405471437150717310)) = box27658_12_gram144_run0 := by decide +kernel

private theorem box27658_12_gram144_run : box27658_12_gram143_left.bind (run row27658Orientation.signs 12 0x954090539540905353415041403195405471437150717310) = box27658_12_gram144_run0 :=
  box27658_12_gram144_run0_eq

private def box27658_12_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram144_run0 0 0 0 7 (108273308129452) false).map Grid.toRows)
private def box27658_12_gram144_left : Option (Grid 12) := box27658_12_gram144_leftRows.map Grid.ofRows
private theorem box27658_12_gram144_left_eq : splitChild? row27658Orientation.signs box27658_12_gram144_run0 0 0 0 7 (108273308129452) false = box27658_12_gram144_left := by decide +kernel

private def box27658_12_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram144_run0 0 0 0 7 (108273308129452) true).map Grid.toRows)
private def box27658_12_gram144_right : Option (Grid 12) := box27658_12_gram144_rightRows.map Grid.ofRows
private theorem box27658_12_gram144_right_eq : splitChild? row27658Orientation.signs box27658_12_gram144_run0 0 0 0 7 (108273308129452) true = box27658_12_gram144_right := by decide +kernel

private def box27658_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram144_left.bind (run row27658Orientation.signs 10 0x9740954050739053534140319540437140717310))).map Grid.toRows)
private def box27658_12_gram145_run0 : Option (Grid 12) := box27658_12_gram145_run0Rows.map Grid.ofRows
private theorem box27658_12_gram145_run0_eq : (box27658_12_gram144_left.bind (run row27658Orientation.signs 10 0x9740954050739053534140319540437140717310)) = box27658_12_gram145_run0 := by decide +kernel

private theorem box27658_12_gram145_run : box27658_12_gram144_left.bind (run row27658Orientation.signs 10 0x9740954050739053534140319540437140717310) = box27658_12_gram145_run0 :=
  box27658_12_gram145_run0_eq

private def box27658_12_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram145_run0 0 0 1 7 (-90230654808491) false).map Grid.toRows)
private def box27658_12_gram145_left : Option (Grid 12) := box27658_12_gram145_leftRows.map Grid.ofRows
private theorem box27658_12_gram145_left_eq : splitChild? row27658Orientation.signs box27658_12_gram145_run0 0 0 1 7 (-90230654808491) false = box27658_12_gram145_left := by decide +kernel

private def box27658_12_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram145_run0 0 0 1 7 (-90230654808491) true).map Grid.toRows)
private def box27658_12_gram145_right : Option (Grid 12) := box27658_12_gram145_rightRows.map Grid.ofRows
private theorem box27658_12_gram145_right_eq : splitChild? row27658Orientation.signs box27658_12_gram145_run0 0 0 1 7 (-90230654808491) true = box27658_12_gram145_right := by decide +kernel

private def box27658_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram145_left.bind (run row27658Orientation.signs 32 0xb876b7a5b6a5b695a76586b4b684b59365936493a7639563765364536352763286718621a321b7909740954065ba86b9a3b96497a9b6b5a6b6a5b69563956175a265a1652174b593867390536532427098409740954065bab6a5b695b593b08365735273905353415041423140319540b384617350739053763265328471547143718271807150714071327021707310))).map Grid.toRows)
private def box27658_12_gram146_run0 : Option (Grid 12) := box27658_12_gram146_run0Rows.map Grid.ofRows
private theorem box27658_12_gram146_run0_eq : (box27658_12_gram145_left.bind (run row27658Orientation.signs 32 0xb876b7a5b6a5b695a76586b4b684b59365936493a7639563765364536352763286718621a321b7909740954065ba86b9a3b96497a9b6b5a6b6a5b69563956175a265a1652174b593867390536532427098409740954065bab6a5b695b593b08365735273905353415041423140319540b384617350739053763265328471547143718271807150714071327021707310)) = box27658_12_gram146_run0 := by decide +kernel

private def box27658_12_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram146_run0.bind (run row27658Orientation.signs 32 0xb876b7a5b6a5b695a76586b4b684b59365936493a7639563765364536352763286718621a321b7909740954065ba86b9a3b96497a9b6b5a6b6a5b69563956175a265a1652174b5938673905365324270))).map Grid.toRows)
private def box27658_12_gram146_run32 : Option (Grid 12) := box27658_12_gram146_run32Rows.map Grid.ofRows
private theorem box27658_12_gram146_run32_eq : (box27658_12_gram146_run0.bind (run row27658Orientation.signs 32 0xb876b7a5b6a5b695a76586b4b684b59365936493a7639563765364536352763286718621a321b7909740954065ba86b9a3b96497a9b6b5a6b6a5b69563956175a265a1652174b5938673905365324270)) = box27658_12_gram146_run32 := by decide +kernel

private def box27658_12_gram146_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram146_run32.bind (run row27658Orientation.signs 8 0xb876b7a5b6a5b695a76586b4b684b593))).map Grid.toRows)
private def box27658_12_gram146_run64 : Option (Grid 12) := box27658_12_gram146_run64Rows.map Grid.ofRows
private theorem box27658_12_gram146_run64_eq : (box27658_12_gram146_run32.bind (run row27658Orientation.signs 8 0xb876b7a5b6a5b695a76586b4b684b593)) = box27658_12_gram146_run64 := by decide +kernel

private theorem box27658_12_gram146_run : box27658_12_gram145_left.bind (run row27658Orientation.signs 72 0xb876b7a5b6a5b695a76586b4b684b59365936493a7639563765364536352763286718621a321b7909740954065ba86b9a3b96497a9b6b5a6b6a5b69563956175a265a1652174b593867390536532427098409740954065bab6a5b695b593b08365735273905353415041423140319540b384617350739053763265328471547143718271807150714071327021707310) = box27658_12_gram146_run64 :=
  run_from_eq row27658Orientation.signs 32 40 0xb876b7a5b6a5b695a76586b4b684b59365936493a7639563765364536352763286718621a321b7909740954065ba86b9a3b96497a9b6b5a6b6a5b69563956175a265a1652174b593867390536532427098409740954065bab6a5b695b593b08365735273905353415041423140319540b384617350739053763265328471547143718271807150714071327021707310 box27658_12_gram146_run0_eq (run_from_eq row27658Orientation.signs 32 8 0xb876b7a5b6a5b695a76586b4b684b59365936493a7639563765364536352763286718621a321b7909740954065ba86b9a3b96497a9b6b5a6b6a5b69563956175a265a1652174b5938673905365324270 box27658_12_gram146_run32_eq (box27658_12_gram146_run64_eq))

def box27658_12_gram146 : Tree 12 := .close 72 0xb876b7a5b6a5b695a76586b4b684b59365936493a7639563765364536352763286718621a321b7909740954065ba86b9a3b96497a9b6b5a6b6a5b69563956175a265a1652174b593867390536532427098409740954065bab6a5b695b593b08365735273905353415041423140319540b384617350739053763265328471547143718271807150714071327021707310
private theorem box27658_12_gram146_checked : box27658_12_gram146.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram145_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram146_run (by decide +kernel)

private def box27658_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram145_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b2a5a265b5936152b781b740954065bab695b593b193b0839253905365328271527150715341217095402130b384b184917450748073905376328471547143715071407132707310))).map Grid.toRows)
private def box27658_12_gram147_run0 : Option (Grid 12) := box27658_12_gram147_run0Rows.map Grid.ofRows
private theorem box27658_12_gram147_run0_eq : (box27658_12_gram145_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b2a5a265b5936152b781b740954065bab695b593b193b0839253905365328271527150715341217095402130b384b184917450748073905376328471547143715071407132707310)) = box27658_12_gram147_run0 := by decide +kernel

private def box27658_12_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram147_run0.bind (run row27658Orientation.signs 8 0x21b8b296b176b6a5b2a5a265b5936152))).map Grid.toRows)
private def box27658_12_gram147_run32 : Option (Grid 12) := box27658_12_gram147_run32Rows.map Grid.ofRows
private theorem box27658_12_gram147_run32_eq : (box27658_12_gram147_run0.bind (run row27658Orientation.signs 8 0x21b8b296b176b6a5b2a5a265b5936152)) = box27658_12_gram147_run32 := by decide +kernel

private theorem box27658_12_gram147_run : box27658_12_gram145_right.bind (run row27658Orientation.signs 40 0x21b8b296b176b6a5b2a5a265b5936152b781b740954065bab695b593b193b0839253905365328271527150715341217095402130b384b184917450748073905376328471547143715071407132707310) = box27658_12_gram147_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x21b8b296b176b6a5b2a5a265b5936152b781b740954065bab695b593b193b0839253905365328271527150715341217095402130b384b184917450748073905376328471547143715071407132707310 box27658_12_gram147_run0_eq (box27658_12_gram147_run32_eq)

def box27658_12_gram147 : Tree 12 := .close 40 0x21b8b296b176b6a5b2a5a265b5936152b781b740954065bab695b593b193b0839253905365328271527150715341217095402130b384b184917450748073905376328471547143715071407132707310
private theorem box27658_12_gram147_checked : box27658_12_gram147.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram145_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram147_run (by decide +kernel)

def box27658_12_gram145 : Tree 12 := .split 10 0x9740954050739053534140319540437140717310 1 7 (-90230654808491) box27658_12_gram146 box27658_12_gram147
private theorem box27658_12_gram145_checked : box27658_12_gram145.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram144_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram145_run box27658_12_gram145_left_eq box27658_12_gram145_right_eq box27658_12_gram146_checked box27658_12_gram147_checked

private def box27658_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram144_right.bind (run row27658Orientation.signs 32 0xb2818271b26121bab287b187a296b176b7a5b6a5a975a1756175b593a763a753a35263526132b781b79092709740954065baa3b9a397a9b6b6a5b2a5b695a265b593b19390536532503197409540914065bab6959174b593b083657352739053534150414031827097409540b384617321735073905376324371827180715071327021707310))).map Grid.toRows)
private def box27658_12_gram148_run0 : Option (Grid 12) := box27658_12_gram148_run0Rows.map Grid.ofRows
private theorem box27658_12_gram148_run0_eq : (box27658_12_gram144_right.bind (run row27658Orientation.signs 32 0xb2818271b26121bab287b187a296b176b7a5b6a5a975a1756175b593a763a753a35263526132b781b79092709740954065baa3b9a397a9b6b6a5b2a5b695a265b593b19390536532503197409540914065bab6959174b593b083657352739053534150414031827097409540b384617321735073905376324371827180715071327021707310)) = box27658_12_gram148_run0 := by decide +kernel

private def box27658_12_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram148_run0.bind (run row27658Orientation.signs 32 0xb2818271b26121bab287b187a296b176b7a5b6a5a975a1756175b593a763a753a35263526132b781b79092709740954065baa3b9a397a9b6b6a5b2a5b695a265b593b1939053))).map Grid.toRows)
private def box27658_12_gram148_run32 : Option (Grid 12) := box27658_12_gram148_run32Rows.map Grid.ofRows
private theorem box27658_12_gram148_run32_eq : (box27658_12_gram148_run0.bind (run row27658Orientation.signs 32 0xb2818271b26121bab287b187a296b176b7a5b6a5a975a1756175b593a763a753a35263526132b781b79092709740954065baa3b9a397a9b6b6a5b2a5b695a265b593b1939053)) = box27658_12_gram148_run32 := by decide +kernel

private def box27658_12_gram148_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram148_run32.bind (run row27658Orientation.signs 3 0xb2818271b261))).map Grid.toRows)
private def box27658_12_gram148_run64 : Option (Grid 12) := box27658_12_gram148_run64Rows.map Grid.ofRows
private theorem box27658_12_gram148_run64_eq : (box27658_12_gram148_run32.bind (run row27658Orientation.signs 3 0xb2818271b261)) = box27658_12_gram148_run64 := by decide +kernel

private theorem box27658_12_gram148_run : box27658_12_gram144_right.bind (run row27658Orientation.signs 67 0xb2818271b26121bab287b187a296b176b7a5b6a5a975a1756175b593a763a753a35263526132b781b79092709740954065baa3b9a397a9b6b6a5b2a5b695a265b593b19390536532503197409540914065bab6959174b593b083657352739053534150414031827097409540b384617321735073905376324371827180715071327021707310) = box27658_12_gram148_run64 :=
  run_from_eq row27658Orientation.signs 32 35 0xb2818271b26121bab287b187a296b176b7a5b6a5a975a1756175b593a763a753a35263526132b781b79092709740954065baa3b9a397a9b6b6a5b2a5b695a265b593b19390536532503197409540914065bab6959174b593b083657352739053534150414031827097409540b384617321735073905376324371827180715071327021707310 box27658_12_gram148_run0_eq (run_from_eq row27658Orientation.signs 32 3 0xb2818271b26121bab287b187a296b176b7a5b6a5a975a1756175b593a763a753a35263526132b781b79092709740954065baa3b9a397a9b6b6a5b2a5b695a265b593b1939053 box27658_12_gram148_run32_eq (box27658_12_gram148_run64_eq))

def box27658_12_gram148 : Tree 12 := .close 67 0xb2818271b26121bab287b187a296b176b7a5b6a5a975a1756175b593a763a753a35263526132b781b79092709740954065baa3b9a397a9b6b6a5b2a5b695a265b593b19390536532503197409540914065bab6959174b593b083657352739053534150414031827097409540b384617321735073905376324371827180715071327021707310
private theorem box27658_12_gram148_checked : box27658_12_gram148.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram144_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram148_run (by decide +kernel)

def box27658_12_gram144 : Tree 12 := .split 12 0x954090539540905353415041403195405471437150717310 0 7 (108273308129452) box27658_12_gram145 box27658_12_gram148
private theorem box27658_12_gram144_checked : box27658_12_gram144.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram143_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram144_run box27658_12_gram144_left_eq box27658_12_gram144_right_eq box27658_12_gram145_checked box27658_12_gram148_checked

private def box27658_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram143_right.bind (run row27658Orientation.signs 18 0x9174974090539540905395409053954042539053534140319540b3848471547143715071))).map Grid.toRows)
private def box27658_12_gram149_run0 : Option (Grid 12) := box27658_12_gram149_run0Rows.map Grid.ofRows
private theorem box27658_12_gram149_run0_eq : (box27658_12_gram143_right.bind (run row27658Orientation.signs 18 0x9174974090539540905395409053954042539053534140319540b3848471547143715071)) = box27658_12_gram149_run0 := by decide +kernel

private theorem box27658_12_gram149_run : box27658_12_gram143_right.bind (run row27658Orientation.signs 18 0x9174974090539540905395409053954042539053534140319540b3848471547143715071) = box27658_12_gram149_run0 :=
  box27658_12_gram149_run0_eq

private def box27658_12_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram149_run0 0 0 0 7 (108273308129452) false).map Grid.toRows)
private def box27658_12_gram149_left : Option (Grid 12) := box27658_12_gram149_leftRows.map Grid.ofRows
private theorem box27658_12_gram149_left_eq : splitChild? row27658Orientation.signs box27658_12_gram149_run0 0 0 0 7 (108273308129452) false = box27658_12_gram149_left := by decide +kernel

private def box27658_12_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram149_run0 0 0 0 7 (108273308129452) true).map Grid.toRows)
private def box27658_12_gram149_right : Option (Grid 12) := box27658_12_gram149_rightRows.map Grid.ofRows
private theorem box27658_12_gram149_right_eq : splitChild? row27658Orientation.signs box27658_12_gram149_run0 0 0 0 7 (108273308129452) true = box27658_12_gram149_right := by decide +kernel

private def box27658_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram149_left.bind (run row27658Orientation.signs 32 0xb182b152b132b5a6b296b6a59265b593b621b32165bab5a6b2969265b593b1936152b621b321927065bab296b593b19390536152b621b32165bab2969174b593b19392536152b6219740954065ba6197b2969174b593b1939053b6219270974095406197b296917492539053b62197409540b296b284b6739253905365326132b2815271427150715341827042702170b7409540b384b184b0845074b193b283b0838273917321738073763243714071327097407310))).map Grid.toRows)
private def box27658_12_gram150_run0 : Option (Grid 12) := box27658_12_gram150_run0Rows.map Grid.ofRows
private theorem box27658_12_gram150_run0_eq : (box27658_12_gram149_left.bind (run row27658Orientation.signs 32 0xb182b152b132b5a6b296b6a59265b593b621b32165bab5a6b2969265b593b1936152b621b321927065bab296b593b19390536152b621b32165bab2969174b593b19392536152b6219740954065ba6197b2969174b593b1939053b6219270974095406197b296917492539053b62197409540b296b284b6739253905365326132b2815271427150715341827042702170b7409540b384b184b0845074b193b283b0838273917321738073763243714071327097407310)) = box27658_12_gram150_run0 := by decide +kernel

private def box27658_12_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram150_run0.bind (run row27658Orientation.signs 32 0xb182b152b132b5a6b296b6a59265b593b621b32165bab5a6b2969265b593b1936152b621b321927065bab296b593b19390536152b621b32165bab2969174b593b19392536152b6219740954065ba6197b2969174b593b1939053b6219270974095406197b296917492539053b62197409540b296b284))).map Grid.toRows)
private def box27658_12_gram150_run32 : Option (Grid 12) := box27658_12_gram150_run32Rows.map Grid.ofRows
private theorem box27658_12_gram150_run32_eq : (box27658_12_gram150_run0.bind (run row27658Orientation.signs 32 0xb182b152b132b5a6b296b6a59265b593b621b32165bab5a6b2969265b593b1936152b621b321927065bab296b593b19390536152b621b32165bab2969174b593b19392536152b6219740954065ba6197b2969174b593b1939053b6219270974095406197b296917492539053b62197409540b296b284)) = box27658_12_gram150_run32 := by decide +kernel

private def box27658_12_gram150_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram150_run32.bind (run row27658Orientation.signs 27 0xb182b152b132b5a6b296b6a59265b593b621b32165bab5a6b2969265b593b1936152b621b321927065bab296b593b19390536152b621))).map Grid.toRows)
private def box27658_12_gram150_run64 : Option (Grid 12) := box27658_12_gram150_run64Rows.map Grid.ofRows
private theorem box27658_12_gram150_run64_eq : (box27658_12_gram150_run32.bind (run row27658Orientation.signs 27 0xb182b152b132b5a6b296b6a59265b593b621b32165bab5a6b2969265b593b1936152b621b321927065bab296b593b19390536152b621)) = box27658_12_gram150_run64 := by decide +kernel

private theorem box27658_12_gram150_run : box27658_12_gram149_left.bind (run row27658Orientation.signs 91 0xb182b152b132b5a6b296b6a59265b593b621b32165bab5a6b2969265b593b1936152b621b321927065bab296b593b19390536152b621b32165bab2969174b593b19392536152b6219740954065ba6197b2969174b593b1939053b6219270974095406197b296917492539053b62197409540b296b284b6739253905365326132b2815271427150715341827042702170b7409540b384b184b0845074b193b283b0838273917321738073763243714071327097407310) = box27658_12_gram150_run64 :=
  run_from_eq row27658Orientation.signs 32 59 0xb182b152b132b5a6b296b6a59265b593b621b32165bab5a6b2969265b593b1936152b621b321927065bab296b593b19390536152b621b32165bab2969174b593b19392536152b6219740954065ba6197b2969174b593b1939053b6219270974095406197b296917492539053b62197409540b296b284b6739253905365326132b2815271427150715341827042702170b7409540b384b184b0845074b193b283b0838273917321738073763243714071327097407310 box27658_12_gram150_run0_eq (run_from_eq row27658Orientation.signs 32 27 0xb182b152b132b5a6b296b6a59265b593b621b32165bab5a6b2969265b593b1936152b621b321927065bab296b593b19390536152b621b32165bab2969174b593b19392536152b6219740954065ba6197b2969174b593b1939053b6219270974095406197b296917492539053b62197409540b296b284 box27658_12_gram150_run32_eq (box27658_12_gram150_run64_eq))

def box27658_12_gram150 : Tree 12 := .close 91 0xb182b152b132b5a6b296b6a59265b593b621b32165bab5a6b2969265b593b1936152b621b321927065bab296b593b19390536152b621b32165bab2969174b593b19392536152b6219740954065ba6197b2969174b593b1939053b6219270974095406197b296917492539053b62197409540b296b284b6739253905365326132b2815271427150715341827042702170b7409540b384b184b0845074b193b283b0838273917321738073763243714071327097407310
private theorem box27658_12_gram150_checked : box27658_12_gram150.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram149_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram150_run (by decide +kernel)

private def box27658_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram149_right.bind (run row27658Orientation.signs 14 0x97409540b19390539540914040715341403186727632437150717310))).map Grid.toRows)
private def box27658_12_gram151_run0 : Option (Grid 12) := box27658_12_gram151_run0Rows.map Grid.ofRows
private theorem box27658_12_gram151_run0_eq : (box27658_12_gram149_right.bind (run row27658Orientation.signs 14 0x97409540b19390539540914040715341403186727632437150717310)) = box27658_12_gram151_run0 := by decide +kernel

private theorem box27658_12_gram151_run : box27658_12_gram149_right.bind (run row27658Orientation.signs 14 0x97409540b19390539540914040715341403186727632437150717310) = box27658_12_gram151_run0 :=
  box27658_12_gram151_run0_eq

private def box27658_12_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram151_run0 0 0 1 7 (-84696524954227) false).map Grid.toRows)
private def box27658_12_gram151_left : Option (Grid 12) := box27658_12_gram151_leftRows.map Grid.ofRows
private theorem box27658_12_gram151_left_eq : splitChild? row27658Orientation.signs box27658_12_gram151_run0 0 0 1 7 (-84696524954227) false = box27658_12_gram151_left := by decide +kernel

private def box27658_12_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram151_run0 0 0 1 7 (-84696524954227) true).map Grid.toRows)
private def box27658_12_gram151_right : Option (Grid 12) := box27658_12_gram151_rightRows.map Grid.ofRows
private theorem box27658_12_gram151_right_eq : splitChild? row27658Orientation.signs box27658_12_gram151_run0 0 0 1 7 (-84696524954227) true = box27658_12_gram151_right := by decide +kernel

private def box27658_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram151_left.bind (run row27658Orientation.signs 32 0x21755263635265bab5a6b6a56395b683653286718621954065ba86b9b6a5b69563956175b593905361529840954065bab695b5939053653282715031954065bab6952174b593657352739053534150419870427097409540b38450749053763254714371807150714071327021707310))).map Grid.toRows)
private def box27658_12_gram152_run0 : Option (Grid 12) := box27658_12_gram152_run0Rows.map Grid.ofRows
private theorem box27658_12_gram152_run0_eq : (box27658_12_gram151_left.bind (run row27658Orientation.signs 32 0x21755263635265bab5a6b6a56395b683653286718621954065ba86b9b6a5b69563956175b593905361529840954065bab695b5939053653282715031954065bab6952174b593657352739053534150419870427097409540b38450749053763254714371807150714071327021707310)) = box27658_12_gram152_run0 := by decide +kernel

private def box27658_12_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram152_run0.bind (run row27658Orientation.signs 24 0x21755263635265bab5a6b6a56395b683653286718621954065ba86b9b6a5b69563956175b593905361529840954065ba))).map Grid.toRows)
private def box27658_12_gram152_run32 : Option (Grid 12) := box27658_12_gram152_run32Rows.map Grid.ofRows
private theorem box27658_12_gram152_run32_eq : (box27658_12_gram152_run0.bind (run row27658Orientation.signs 24 0x21755263635265bab5a6b6a56395b683653286718621954065ba86b9b6a5b69563956175b593905361529840954065ba)) = box27658_12_gram152_run32 := by decide +kernel

private theorem box27658_12_gram152_run : box27658_12_gram151_left.bind (run row27658Orientation.signs 56 0x21755263635265bab5a6b6a56395b683653286718621954065ba86b9b6a5b69563956175b593905361529840954065bab695b5939053653282715031954065bab6952174b593657352739053534150419870427097409540b38450749053763254714371807150714071327021707310) = box27658_12_gram152_run32 :=
  run_from_eq row27658Orientation.signs 32 24 0x21755263635265bab5a6b6a56395b683653286718621954065ba86b9b6a5b69563956175b593905361529840954065bab695b5939053653282715031954065bab6952174b593657352739053534150419870427097409540b38450749053763254714371807150714071327021707310 box27658_12_gram152_run0_eq (box27658_12_gram152_run32_eq)

def box27658_12_gram152 : Tree 12 := .close 56 0x21755263635265bab5a6b6a56395b683653286718621954065ba86b9b6a5b69563956175b593905361529840954065bab695b5939053653282715031954065bab6952174b593657352739053534150419870427097409540b38450749053763254714371807150714071327021707310
private theorem box27658_12_gram152_checked : box27658_12_gram152.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram151_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram152_run (by decide +kernel)

private def box27658_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram151_right.bind (run row27658Orientation.signs 32 0xb1a2b182a152b13282b1b296b6a5a2659265b593b1939253b621954065ba6197b296b695b2849174b593b1939253905365326132b28182715271427150715341b290927021709740954091402130b38491745074b0838471547143715071407132707310))).map Grid.toRows)
private def box27658_12_gram153_run0 : Option (Grid 12) := box27658_12_gram153_run0Rows.map Grid.ofRows
private theorem box27658_12_gram153_run0_eq : (box27658_12_gram151_right.bind (run row27658Orientation.signs 32 0xb1a2b182a152b13282b1b296b6a5a2659265b593b1939253b621954065ba6197b296b695b2849174b593b1939253905365326132b28182715271427150715341b290927021709740954091402130b38491745074b0838471547143715071407132707310)) = box27658_12_gram153_run0 := by decide +kernel

private def box27658_12_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram153_run0.bind (run row27658Orientation.signs 18 0xb1a2b182a152b13282b1b296b6a5a2659265b593b1939253b621954065ba6197b296b695))).map Grid.toRows)
private def box27658_12_gram153_run32 : Option (Grid 12) := box27658_12_gram153_run32Rows.map Grid.ofRows
private theorem box27658_12_gram153_run32_eq : (box27658_12_gram153_run0.bind (run row27658Orientation.signs 18 0xb1a2b182a152b13282b1b296b6a5a2659265b593b1939253b621954065ba6197b296b695)) = box27658_12_gram153_run32 := by decide +kernel

private theorem box27658_12_gram153_run : box27658_12_gram151_right.bind (run row27658Orientation.signs 50 0xb1a2b182a152b13282b1b296b6a5a2659265b593b1939253b621954065ba6197b296b695b2849174b593b1939253905365326132b28182715271427150715341b290927021709740954091402130b38491745074b0838471547143715071407132707310) = box27658_12_gram153_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0xb1a2b182a152b13282b1b296b6a5a2659265b593b1939253b621954065ba6197b296b695b2849174b593b1939253905365326132b28182715271427150715341b290927021709740954091402130b38491745074b0838471547143715071407132707310 box27658_12_gram153_run0_eq (box27658_12_gram153_run32_eq)

def box27658_12_gram153 : Tree 12 := .close 50 0xb1a2b182a152b13282b1b296b6a5a2659265b593b1939253b621954065ba6197b296b695b2849174b593b1939253905365326132b28182715271427150715341b290927021709740954091402130b38491745074b0838471547143715071407132707310
private theorem box27658_12_gram153_checked : box27658_12_gram153.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram151_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram153_run (by decide +kernel)

def box27658_12_gram151 : Tree 12 := .split 14 0x97409540b19390539540914040715341403186727632437150717310 1 7 (-84696524954227) box27658_12_gram152 box27658_12_gram153
private theorem box27658_12_gram151_checked : box27658_12_gram151.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram149_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram151_run box27658_12_gram151_left_eq box27658_12_gram151_right_eq box27658_12_gram152_checked box27658_12_gram153_checked

def box27658_12_gram149 : Tree 12 := .split 18 0x9174974090539540905395409053954042539053534140319540b3848471547143715071 0 7 (108273308129452) box27658_12_gram150 box27658_12_gram151
private theorem box27658_12_gram149_checked : box27658_12_gram149.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram143_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram149_run box27658_12_gram149_left_eq box27658_12_gram149_right_eq box27658_12_gram150_checked box27658_12_gram151_checked

def box27658_12_gram143 : Tree 12 := .split 3 0x807132707310 1 7 (-87463589881359) box27658_12_gram144 box27658_12_gram149
private theorem box27658_12_gram143_checked : box27658_12_gram143.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram135_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram143_run box27658_12_gram143_left_eq box27658_12_gram143_right_eq box27658_12_gram144_checked box27658_12_gram149_checked

def box27658_12_gram135 : Tree 12 := .split 3 0x765343505071 0 7 (102827631686452) box27658_12_gram136 box27658_12_gram143
theorem box27658_12_gram135_checked : box27658_12_gram135.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram134_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram135_run box27658_12_gram135_left_eq box27658_12_gram135_right_eq box27658_12_gram136_checked box27658_12_gram143_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

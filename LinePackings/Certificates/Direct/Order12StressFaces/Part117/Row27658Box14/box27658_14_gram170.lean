module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.Bounds

/-! # Gram checks for row 27658 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram142_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27658_14_gram170_run0 : Option (Grid 12) := box27658_14_gram170_run0Rows.map Grid.ofRows
private theorem box27658_14_gram170_run0_eq : (box27658_14_gram142_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_14_gram170_run0 := by decide +kernel

private theorem box27658_14_gram170_run : box27658_14_gram142_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_14_gram170_run0 :=
  box27658_14_gram170_run0_eq

private def box27658_14_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram170_run0 0 0 0 7 (103251776723324) false).map Grid.toRows)
private def box27658_14_gram170_left : Option (Grid 12) := box27658_14_gram170_leftRows.map Grid.ofRows
private theorem box27658_14_gram170_left_eq : splitChild? row27658Orientation.signs box27658_14_gram170_run0 0 0 0 7 (103251776723324) false = box27658_14_gram170_left := by decide +kernel

private def box27658_14_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram170_run0 0 0 0 7 (103251776723324) true).map Grid.toRows)
private def box27658_14_gram170_right : Option (Grid 12) := box27658_14_gram170_rightRows.map Grid.ofRows
private theorem box27658_14_gram170_right_eq : splitChild? row27658Orientation.signs box27658_14_gram170_run0 0 0 0 7 (103251776723324) true = box27658_14_gram170_right := by decide +kernel

private def box27658_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram170_left.bind (run row27658Orientation.signs 18 0xb193b3844350b2909270827042302130b0845074b0839173807343714071327097307310))).map Grid.toRows)
private def box27658_14_gram171_run0 : Option (Grid 12) := box27658_14_gram171_run0Rows.map Grid.ofRows
private theorem box27658_14_gram171_run0_eq : (box27658_14_gram170_left.bind (run row27658Orientation.signs 18 0xb193b3844350b2909270827042302130b0845074b0839173807343714071327097307310)) = box27658_14_gram171_run0 := by decide +kernel

private theorem box27658_14_gram171_run : box27658_14_gram170_left.bind (run row27658Orientation.signs 18 0xb193b3844350b2909270827042302130b0845074b0839173807343714071327097307310) = box27658_14_gram171_run0 :=
  box27658_14_gram171_run0_eq

private def box27658_14_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram171_run0 0 0 1 7 (-77171380648654) false).map Grid.toRows)
private def box27658_14_gram171_left : Option (Grid 12) := box27658_14_gram171_leftRows.map Grid.ofRows
private theorem box27658_14_gram171_left_eq : splitChild? row27658Orientation.signs box27658_14_gram171_run0 0 0 1 7 (-77171380648654) false = box27658_14_gram171_left := by decide +kernel

private def box27658_14_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram171_run0 0 0 1 7 (-77171380648654) true).map Grid.toRows)
private def box27658_14_gram171_right : Option (Grid 12) := box27658_14_gram171_rightRows.map Grid.ofRows
private theorem box27658_14_gram171_right_eq : splitChild? row27658Orientation.signs box27658_14_gram171_run0 0 0 1 7 (-77171380648654) true = box27658_14_gram171_right := by decide +kernel

private def box27658_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram171_left.bind (run row27658Orientation.signs 14 0x90539540905395405310847154718271527180715071407185212170))).map Grid.toRows)
private def box27658_14_gram172_run0 : Option (Grid 12) := box27658_14_gram172_run0Rows.map Grid.ofRows
private theorem box27658_14_gram172_run0_eq : (box27658_14_gram171_left.bind (run row27658Orientation.signs 14 0x90539540905395405310847154718271527180715071407185212170)) = box27658_14_gram172_run0 := by decide +kernel

private theorem box27658_14_gram172_run : box27658_14_gram171_left.bind (run row27658Orientation.signs 14 0x90539540905395405310847154718271527180715071407185212170) = box27658_14_gram172_run0 :=
  box27658_14_gram172_run0_eq

private def box27658_14_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram172_run0 0 0 0 7 (97932247118708) false).map Grid.toRows)
private def box27658_14_gram172_left : Option (Grid 12) := box27658_14_gram172_leftRows.map Grid.ofRows
private theorem box27658_14_gram172_left_eq : splitChild? row27658Orientation.signs box27658_14_gram172_run0 0 0 0 7 (97932247118708) false = box27658_14_gram172_left := by decide +kernel

private def box27658_14_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram172_run0 0 0 0 7 (97932247118708) true).map Grid.toRows)
private def box27658_14_gram172_right : Option (Grid 12) := box27658_14_gram172_rightRows.map Grid.ofRows
private theorem box27658_14_gram172_right_eq : splitChild? row27658Orientation.signs box27658_14_gram172_run0 0 0 0 7 (97932247118708) true = box27658_14_gram172_right := by decide +kernel

private def box27658_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram172_left.bind (run row27658Orientation.signs 31 0x817484b2b482b281b296b18492538132b62184708270b1705310b296b284b084827380739253b6436132b281437152714271507140714270327021707310))).map Grid.toRows)
private def box27658_14_gram173_run0 : Option (Grid 12) := box27658_14_gram173_run0Rows.map Grid.ofRows
private theorem box27658_14_gram173_run0_eq : (box27658_14_gram172_left.bind (run row27658Orientation.signs 31 0x817484b2b482b281b296b18492538132b62184708270b1705310b296b284b084827380739253b6436132b281437152714271507140714270327021707310)) = box27658_14_gram173_run0 := by decide +kernel

private theorem box27658_14_gram173_run : box27658_14_gram172_left.bind (run row27658Orientation.signs 31 0x817484b2b482b281b296b18492538132b62184708270b1705310b296b284b084827380739253b6436132b281437152714271507140714270327021707310) = box27658_14_gram173_run0 :=
  box27658_14_gram173_run0_eq

def box27658_14_gram173 : Tree 12 := .close 31 0x817484b2b482b281b296b18492538132b62184708270b1705310b296b284b084827380739253b6436132b281437152714271507140714270327021707310
private theorem box27658_14_gram173_checked : box27658_14_gram173.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram172_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram173_run (by decide +kernel)

private def box27658_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram172_right.bind (run row27658Orientation.signs 32 0xb48282b1b471b7218270b29692659253b1828072813282b1954065bab587b187b5a6b721b62165bab587b187b296b593925390536152b281b721b321954065bab187b296b1849253905385718471b721b621b5409540b296b184b084b68392539053b6428132b2818471b621862182704270b1709540813053106497b384b084b673807390536472863276326132b28143715271427180715071407153213270b1702170b740974095407310))).map Grid.toRows)
private def box27658_14_gram174_run0 : Option (Grid 12) := box27658_14_gram174_run0Rows.map Grid.ofRows
private theorem box27658_14_gram174_run0_eq : (box27658_14_gram172_right.bind (run row27658Orientation.signs 32 0xb48282b1b471b7218270b29692659253b1828072813282b1954065bab587b187b5a6b721b62165bab587b187b296b593925390536152b281b721b321954065bab187b296b1849253905385718471b721b621b5409540b296b184b084b68392539053b6428132b2818471b621862182704270b1709540813053106497b384b084b673807390536472863276326132b28143715271427180715071407153213270b1702170b740974095407310)) = box27658_14_gram174_run0 := by decide +kernel

private def box27658_14_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram174_run0.bind (run row27658Orientation.signs 32 0xb48282b1b471b7218270b29692659253b1828072813282b1954065bab587b187b5a6b721b62165bab587b187b296b593925390536152b281b721b321954065bab187b296b1849253905385718471b721b621b5409540b296b184b084b68392539053b6428132b2818471b621))).map Grid.toRows)
private def box27658_14_gram174_run32 : Option (Grid 12) := box27658_14_gram174_run32Rows.map Grid.ofRows
private theorem box27658_14_gram174_run32_eq : (box27658_14_gram174_run0.bind (run row27658Orientation.signs 32 0xb48282b1b471b7218270b29692659253b1828072813282b1954065bab587b187b5a6b721b62165bab587b187b296b593925390536152b281b721b321954065bab187b296b1849253905385718471b721b621b5409540b296b184b084b68392539053b6428132b2818471b621)) = box27658_14_gram174_run32 := by decide +kernel

private def box27658_14_gram174_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram174_run32.bind (run row27658Orientation.signs 22 0xb48282b1b471b7218270b29692659253b1828072813282b1954065bab587b187b5a6b721b62165bab587b187))).map Grid.toRows)
private def box27658_14_gram174_run64 : Option (Grid 12) := box27658_14_gram174_run64Rows.map Grid.ofRows
private theorem box27658_14_gram174_run64_eq : (box27658_14_gram174_run32.bind (run row27658Orientation.signs 22 0xb48282b1b471b7218270b29692659253b1828072813282b1954065bab587b187b5a6b721b62165bab587b187)) = box27658_14_gram174_run64 := by decide +kernel

private theorem box27658_14_gram174_run : box27658_14_gram172_right.bind (run row27658Orientation.signs 86 0xb48282b1b471b7218270b29692659253b1828072813282b1954065bab587b187b5a6b721b62165bab587b187b296b593925390536152b281b721b321954065bab187b296b1849253905385718471b721b621b5409540b296b184b084b68392539053b6428132b2818471b621862182704270b1709540813053106497b384b084b673807390536472863276326132b28143715271427180715071407153213270b1702170b740974095407310) = box27658_14_gram174_run64 :=
  run_from_eq row27658Orientation.signs 32 54 0xb48282b1b471b7218270b29692659253b1828072813282b1954065bab587b187b5a6b721b62165bab587b187b296b593925390536152b281b721b321954065bab187b296b1849253905385718471b721b621b5409540b296b184b084b68392539053b6428132b2818471b621862182704270b1709540813053106497b384b084b673807390536472863276326132b28143715271427180715071407153213270b1702170b740974095407310 box27658_14_gram174_run0_eq (run_from_eq row27658Orientation.signs 32 22 0xb48282b1b471b7218270b29692659253b1828072813282b1954065bab587b187b5a6b721b62165bab587b187b296b593925390536152b281b721b321954065bab187b296b1849253905385718471b721b621b5409540b296b184b084b68392539053b6428132b2818471b621 box27658_14_gram174_run32_eq (box27658_14_gram174_run64_eq))

def box27658_14_gram174 : Tree 12 := .close 86 0xb48282b1b471b7218270b29692659253b1828072813282b1954065bab587b187b5a6b721b62165bab587b187b296b593925390536152b281b721b321954065bab187b296b1849253905385718471b721b621b5409540b296b184b084b68392539053b6428132b2818471b621862182704270b1709540813053106497b384b084b673807390536472863276326132b28143715271427180715071407153213270b1702170b740974095407310
private theorem box27658_14_gram174_checked : box27658_14_gram174.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram172_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram174_run (by decide +kernel)

def box27658_14_gram172 : Tree 12 := .split 14 0x90539540905395405310847154718271527180715071407185212170 0 7 (97932247118708) box27658_14_gram173 box27658_14_gram174
private theorem box27658_14_gram172_checked : box27658_14_gram172.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram171_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram172_run box27658_14_gram172_left_eq box27658_14_gram172_right_eq box27658_14_gram173_checked box27658_14_gram174_checked

private def box27658_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram171_right.bind (run row27658Orientation.signs 11 0xb0848073b28184715471827152715071407121707310))).map Grid.toRows)
private def box27658_14_gram175_run0 : Option (Grid 12) := box27658_14_gram175_run0Rows.map Grid.ofRows
private theorem box27658_14_gram175_run0_eq : (box27658_14_gram171_right.bind (run row27658Orientation.signs 11 0xb0848073b28184715471827152715071407121707310)) = box27658_14_gram175_run0 := by decide +kernel

private theorem box27658_14_gram175_run : box27658_14_gram171_right.bind (run row27658Orientation.signs 11 0xb0848073b28184715471827152715071407121707310) = box27658_14_gram175_run0 :=
  box27658_14_gram175_run0_eq

private def box27658_14_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram175_run0 0 0 0 7 (97932247118708) false).map Grid.toRows)
private def box27658_14_gram175_left : Option (Grid 12) := box27658_14_gram175_leftRows.map Grid.ofRows
private theorem box27658_14_gram175_left_eq : splitChild? row27658Orientation.signs box27658_14_gram175_run0 0 0 0 7 (97932247118708) false = box27658_14_gram175_left := by decide +kernel

private def box27658_14_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram175_run0 0 0 0 7 (97932247118708) true).map Grid.toRows)
private def box27658_14_gram175_right : Option (Grid 12) := box27658_14_gram175_rightRows.map Grid.ofRows
private theorem box27658_14_gram175_right_eq : splitChild? row27658Orientation.signs box27658_14_gram175_run0 0 0 0 7 (97932247118708) true = box27658_14_gram175_right := by decide +kernel

private def box27658_14_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram175_left.bind (run row27658Orientation.signs 32 0xb182b172813282b1b781b2818271b72121b8b296b18492538132b62184708270b170954053103210b296b284b084827380739253905361325271507140715321847042703270217095407310))).map Grid.toRows)
private def box27658_14_gram176_run0 : Option (Grid 12) := box27658_14_gram176_run0Rows.map Grid.ofRows
private theorem box27658_14_gram176_run0_eq : (box27658_14_gram175_left.bind (run row27658Orientation.signs 32 0xb182b172813282b1b781b2818271b72121b8b296b18492538132b62184708270b170954053103210b296b284b084827380739253905361325271507140715321847042703270217095407310)) = box27658_14_gram176_run0 := by decide +kernel

private def box27658_14_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram176_run0.bind (run row27658Orientation.signs 6 0xb182b172813282b1b781b281))).map Grid.toRows)
private def box27658_14_gram176_run32 : Option (Grid 12) := box27658_14_gram176_run32Rows.map Grid.ofRows
private theorem box27658_14_gram176_run32_eq : (box27658_14_gram176_run0.bind (run row27658Orientation.signs 6 0xb182b172813282b1b781b281)) = box27658_14_gram176_run32 := by decide +kernel

private theorem box27658_14_gram176_run : box27658_14_gram175_left.bind (run row27658Orientation.signs 38 0xb182b172813282b1b781b2818271b72121b8b296b18492538132b62184708270b170954053103210b296b284b084827380739253905361325271507140715321847042703270217095407310) = box27658_14_gram176_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0xb182b172813282b1b781b2818271b72121b8b296b18492538132b62184708270b170954053103210b296b284b084827380739253905361325271507140715321847042703270217095407310 box27658_14_gram176_run0_eq (box27658_14_gram176_run32_eq)

def box27658_14_gram176 : Tree 12 := .close 38 0xb182b172813282b1b781b2818271b72121b8b296b18492538132b62184708270b170954053103210b296b284b084827380739253905361325271507140715321847042703270217095407310
private theorem box27658_14_gram176_checked : box27658_14_gram176.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram175_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram176_run (by decide +kernel)

private def box27658_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram175_right.bind (run row27658Orientation.signs 32 0xb182b172813282b1b781b281827121b8b296b184925381328471b721b621827095405310b296b284b1848073925390538132613252718071507140715321827042703270b170217095407310))).map Grid.toRows)
private def box27658_14_gram177_run0 : Option (Grid 12) := box27658_14_gram177_run0Rows.map Grid.ofRows
private theorem box27658_14_gram177_run0_eq : (box27658_14_gram175_right.bind (run row27658Orientation.signs 32 0xb182b172813282b1b781b281827121b8b296b184925381328471b721b621827095405310b296b284b1848073925390538132613252718071507140715321827042703270b170217095407310)) = box27658_14_gram177_run0 := by decide +kernel

private def box27658_14_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram177_run0.bind (run row27658Orientation.signs 6 0xb182b172813282b1b781b281))).map Grid.toRows)
private def box27658_14_gram177_run32 : Option (Grid 12) := box27658_14_gram177_run32Rows.map Grid.ofRows
private theorem box27658_14_gram177_run32_eq : (box27658_14_gram177_run0.bind (run row27658Orientation.signs 6 0xb182b172813282b1b781b281)) = box27658_14_gram177_run32 := by decide +kernel

private theorem box27658_14_gram177_run : box27658_14_gram175_right.bind (run row27658Orientation.signs 38 0xb182b172813282b1b781b281827121b8b296b184925381328471b721b621827095405310b296b284b1848073925390538132613252718071507140715321827042703270b170217095407310) = box27658_14_gram177_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0xb182b172813282b1b781b281827121b8b296b184925381328471b721b621827095405310b296b284b1848073925390538132613252718071507140715321827042703270b170217095407310 box27658_14_gram177_run0_eq (box27658_14_gram177_run32_eq)

def box27658_14_gram177 : Tree 12 := .close 38 0xb182b172813282b1b781b281827121b8b296b184925381328471b721b621827095405310b296b284b1848073925390538132613252718071507140715321827042703270b170217095407310
private theorem box27658_14_gram177_checked : box27658_14_gram177.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram175_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram177_run (by decide +kernel)

def box27658_14_gram175 : Tree 12 := .split 11 0xb0848073b28184715471827152715071407121707310 0 7 (97932247118708) box27658_14_gram176 box27658_14_gram177
private theorem box27658_14_gram175_checked : box27658_14_gram175.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram171_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram175_run box27658_14_gram175_left_eq box27658_14_gram175_right_eq box27658_14_gram176_checked box27658_14_gram177_checked

def box27658_14_gram171 : Tree 12 := .split 18 0xb193b3844350b2909270827042302130b0845074b0839173807343714071327097307310 1 7 (-77171380648654) box27658_14_gram172 box27658_14_gram175
private theorem box27658_14_gram171_checked : box27658_14_gram171.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram170_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram171_run box27658_14_gram171_left_eq box27658_14_gram171_right_eq box27658_14_gram172_checked box27658_14_gram175_checked

private def box27658_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram170_right.bind (run row27658Orientation.signs 11 0xb3849753403143509540213043718071507132707310))).map Grid.toRows)
private def box27658_14_gram178_run0 : Option (Grid 12) := box27658_14_gram178_run0Rows.map Grid.ofRows
private theorem box27658_14_gram178_run0_eq : (box27658_14_gram170_right.bind (run row27658Orientation.signs 11 0xb3849753403143509540213043718071507132707310)) = box27658_14_gram178_run0 := by decide +kernel

private theorem box27658_14_gram178_run : box27658_14_gram170_right.bind (run row27658Orientation.signs 11 0xb3849753403143509540213043718071507132707310) = box27658_14_gram178_run0 :=
  box27658_14_gram178_run0_eq

private def box27658_14_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram178_run0 0 0 1 7 (-77171380648654) false).map Grid.toRows)
private def box27658_14_gram178_left : Option (Grid 12) := box27658_14_gram178_leftRows.map Grid.ofRows
private theorem box27658_14_gram178_left_eq : splitChild? row27658Orientation.signs box27658_14_gram178_run0 0 0 1 7 (-77171380648654) false = box27658_14_gram178_left := by decide +kernel

private def box27658_14_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram178_run0 0 0 1 7 (-77171380648654) true).map Grid.toRows)
private def box27658_14_gram178_right : Option (Grid 12) := box27658_14_gram178_rightRows.map Grid.ofRows
private theorem box27658_14_gram178_right_eq : splitChild? row27658Orientation.signs box27658_14_gram178_run0 0 0 1 7 (-77171380648654) true = box27658_14_gram178_right := by decide +kernel

private def box27658_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram178_left.bind (run row27658Orientation.signs 16 0xb19391749740905395404071534142314031b384b08354714371807150717310))).map Grid.toRows)
private def box27658_14_gram179_run0 : Option (Grid 12) := box27658_14_gram179_run0Rows.map Grid.ofRows
private theorem box27658_14_gram179_run0_eq : (box27658_14_gram178_left.bind (run row27658Orientation.signs 16 0xb19391749740905395404071534142314031b384b08354714371807150717310)) = box27658_14_gram179_run0 := by decide +kernel

private theorem box27658_14_gram179_run : box27658_14_gram178_left.bind (run row27658Orientation.signs 16 0xb19391749740905395404071534142314031b384b08354714371807150717310) = box27658_14_gram179_run0 :=
  box27658_14_gram179_run0_eq

private def box27658_14_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram179_run0 0 0 0 7 (108571306327939) false).map Grid.toRows)
private def box27658_14_gram179_left : Option (Grid 12) := box27658_14_gram179_leftRows.map Grid.ofRows
private theorem box27658_14_gram179_left_eq : splitChild? row27658Orientation.signs box27658_14_gram179_run0 0 0 0 7 (108571306327939) false = box27658_14_gram179_left := by decide +kernel

private def box27658_14_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram179_run0 0 0 0 7 (108571306327939) true).map Grid.toRows)
private def box27658_14_gram179_right : Option (Grid 12) := box27658_14_gram179_rightRows.map Grid.ofRows
private theorem box27658_14_gram179_right_eq : splitChild? row27658Orientation.signs box27658_14_gram179_run0 0 0 0 7 (108571306327939) true = box27658_14_gram179_right := by decide +kernel

private def box27658_14_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram179_left.bind (run row27658Orientation.signs 32 0x65bab2969265b593b193b32165ba86b9b2969265b593b1936152b321987065bab29692659174b593b193b3219740954065bab2969265b593b19392539053b32165ba9174b593b193b32197409540b2969265b19365ba9174b593b621b321b193925390536152b3219740954065bab2969174b59392539053b621b32197409540b29692539053b281b621b74095405310b284b184b0849053b281847150715321827095408130b296807350739253905361325371527142714071b29092703270217097407310))).map Grid.toRows)
private def box27658_14_gram180_run0 : Option (Grid 12) := box27658_14_gram180_run0Rows.map Grid.ofRows
private theorem box27658_14_gram180_run0_eq : (box27658_14_gram179_left.bind (run row27658Orientation.signs 32 0x65bab2969265b593b193b32165ba86b9b2969265b593b1936152b321987065bab29692659174b593b193b3219740954065bab2969265b593b19392539053b32165ba9174b593b193b32197409540b2969265b19365ba9174b593b621b321b193925390536152b3219740954065bab2969174b59392539053b621b32197409540b29692539053b281b621b74095405310b284b184b0849053b281847150715321827095408130b296807350739253905361325371527142714071b29092703270217097407310)) = box27658_14_gram180_run0 := by decide +kernel

private def box27658_14_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram180_run0.bind (run row27658Orientation.signs 32 0x65bab2969265b593b193b32165ba86b9b2969265b593b1936152b321987065bab29692659174b593b193b3219740954065bab2969265b593b19392539053b32165ba9174b593b193b32197409540b2969265b19365ba9174b593b621b321b193925390536152b3219740954065bab2969174b59392539053b621b32197409540b29692539053))).map Grid.toRows)
private def box27658_14_gram180_run32 : Option (Grid 12) := box27658_14_gram180_run32Rows.map Grid.ofRows
private theorem box27658_14_gram180_run32_eq : (box27658_14_gram180_run0.bind (run row27658Orientation.signs 32 0x65bab2969265b593b193b32165ba86b9b2969265b593b1936152b321987065bab29692659174b593b193b3219740954065bab2969265b593b19392539053b32165ba9174b593b193b32197409540b2969265b19365ba9174b593b621b321b193925390536152b3219740954065bab2969174b59392539053b621b32197409540b29692539053)) = box27658_14_gram180_run32 := by decide +kernel

private def box27658_14_gram180_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram180_run32.bind (run row27658Orientation.signs 32 0x65bab2969265b593b193b32165ba86b9b2969265b593b1936152b321987065bab29692659174b593b193b3219740954065bab2969265b593b19392539053b32165ba9174b593))).map Grid.toRows)
private def box27658_14_gram180_run64 : Option (Grid 12) := box27658_14_gram180_run64Rows.map Grid.ofRows
private theorem box27658_14_gram180_run64_eq : (box27658_14_gram180_run32.bind (run row27658Orientation.signs 32 0x65bab2969265b593b193b32165ba86b9b2969265b593b1936152b321987065bab29692659174b593b193b3219740954065bab2969265b593b19392539053b32165ba9174b593)) = box27658_14_gram180_run64 := by decide +kernel

private def box27658_14_gram180_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram180_run64.bind (run row27658Orientation.signs 3 0x65bab2969265))).map Grid.toRows)
private def box27658_14_gram180_run96 : Option (Grid 12) := box27658_14_gram180_run96Rows.map Grid.ofRows
private theorem box27658_14_gram180_run96_eq : (box27658_14_gram180_run64.bind (run row27658Orientation.signs 3 0x65bab2969265)) = box27658_14_gram180_run96 := by decide +kernel

private theorem box27658_14_gram180_run : box27658_14_gram179_left.bind (run row27658Orientation.signs 99 0x65bab2969265b593b193b32165ba86b9b2969265b593b1936152b321987065bab29692659174b593b193b3219740954065bab2969265b593b19392539053b32165ba9174b593b193b32197409540b2969265b19365ba9174b593b621b321b193925390536152b3219740954065bab2969174b59392539053b621b32197409540b29692539053b281b621b74095405310b284b184b0849053b281847150715321827095408130b296807350739253905361325371527142714071b29092703270217097407310) = box27658_14_gram180_run96 :=
  run_from_eq row27658Orientation.signs 32 67 0x65bab2969265b593b193b32165ba86b9b2969265b593b1936152b321987065bab29692659174b593b193b3219740954065bab2969265b593b19392539053b32165ba9174b593b193b32197409540b2969265b19365ba9174b593b621b321b193925390536152b3219740954065bab2969174b59392539053b621b32197409540b29692539053b281b621b74095405310b284b184b0849053b281847150715321827095408130b296807350739253905361325371527142714071b29092703270217097407310 box27658_14_gram180_run0_eq (run_from_eq row27658Orientation.signs 32 35 0x65bab2969265b593b193b32165ba86b9b2969265b593b1936152b321987065bab29692659174b593b193b3219740954065bab2969265b593b19392539053b32165ba9174b593b193b32197409540b2969265b19365ba9174b593b621b321b193925390536152b3219740954065bab2969174b59392539053b621b32197409540b29692539053 box27658_14_gram180_run32_eq (run_from_eq row27658Orientation.signs 32 3 0x65bab2969265b593b193b32165ba86b9b2969265b593b1936152b321987065bab29692659174b593b193b3219740954065bab2969265b593b19392539053b32165ba9174b593 box27658_14_gram180_run64_eq (box27658_14_gram180_run96_eq)))

private def box27658_14_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram180_run96 0 0 1 7 (-79859881670318) false).map Grid.toRows)
private def box27658_14_gram180_left : Option (Grid 12) := box27658_14_gram180_leftRows.map Grid.ofRows
private theorem box27658_14_gram180_left_eq : splitChild? row27658Orientation.signs box27658_14_gram180_run96 0 0 1 7 (-79859881670318) false = box27658_14_gram180_left := by decide +kernel

private def box27658_14_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram180_run96 0 0 1 7 (-79859881670318) true).map Grid.toRows)
private def box27658_14_gram180_right : Option (Grid 12) := box27658_14_gram180_rightRows.map Grid.ofRows
private theorem box27658_14_gram180_right_eq : splitChild? row27658Orientation.signs box27658_14_gram180_run96 0 0 1 7 (-79859881670318) true = box27658_14_gram180_right := by decide +kernel

private def box27658_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram180_left.bind (run row27658Orientation.signs 27 0x108381b2b1528270b187b5a6b2969265b284b68381738073925363526532847153718271527142718071b7218621b321327021707310))).map Grid.toRows)
private def box27658_14_gram181_run0 : Option (Grid 12) := box27658_14_gram181_run0Rows.map Grid.ofRows
private theorem box27658_14_gram181_run0_eq : (box27658_14_gram180_left.bind (run row27658Orientation.signs 27 0x108381b2b1528270b187b5a6b2969265b284b68381738073925363526532847153718271527142718071b7218621b321327021707310)) = box27658_14_gram181_run0 := by decide +kernel

private theorem box27658_14_gram181_run : box27658_14_gram180_left.bind (run row27658Orientation.signs 27 0x108381b2b1528270b187b5a6b2969265b284b68381738073925363526532847153718271527142718071b7218621b321327021707310) = box27658_14_gram181_run0 :=
  box27658_14_gram181_run0_eq

def box27658_14_gram181 : Tree 12 := .close 27 0x108381b2b1528270b187b5a6b2969265b284b68381738073925363526532847153718271527142718071b7218621b321327021707310
private theorem box27658_14_gram181_checked : box27658_14_gram181.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram180_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram181_run (by decide +kernel)

private def box27658_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram180_right.bind (run row27658Orientation.signs 18 0x84b282b1b281847182708130b187b296926581738073925352714271b721532121707310))).map Grid.toRows)
private def box27658_14_gram182_run0 : Option (Grid 12) := box27658_14_gram182_run0Rows.map Grid.ofRows
private theorem box27658_14_gram182_run0_eq : (box27658_14_gram180_right.bind (run row27658Orientation.signs 18 0x84b282b1b281847182708130b187b296926581738073925352714271b721532121707310)) = box27658_14_gram182_run0 := by decide +kernel

private theorem box27658_14_gram182_run : box27658_14_gram180_right.bind (run row27658Orientation.signs 18 0x84b282b1b281847182708130b187b296926581738073925352714271b721532121707310) = box27658_14_gram182_run0 :=
  box27658_14_gram182_run0_eq

def box27658_14_gram182 : Tree 12 := .close 18 0x84b282b1b281847182708130b187b296926581738073925352714271b721532121707310
private theorem box27658_14_gram182_checked : box27658_14_gram182.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram180_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram182_run (by decide +kernel)

def box27658_14_gram180 : Tree 12 := .split 99 0x65bab2969265b593b193b32165ba86b9b2969265b593b1936152b321987065bab29692659174b593b193b3219740954065bab2969265b593b19392539053b32165ba9174b593b193b32197409540b2969265b19365ba9174b593b621b321b193925390536152b3219740954065bab2969174b59392539053b621b32197409540b29692539053b281b621b74095405310b284b184b0849053b281847150715321827095408130b296807350739253905361325371527142714071b29092703270217097407310 1 7 (-79859881670318) box27658_14_gram181 box27658_14_gram182
private theorem box27658_14_gram180_checked : box27658_14_gram180.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram179_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram180_run box27658_14_gram180_left_eq box27658_14_gram180_right_eq box27658_14_gram181_checked box27658_14_gram182_checked

private def box27658_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram179_right.bind (run row27658Orientation.signs 32 0xb296b621b296b621b296b193b621b2969174b1939870927097409540917492539053974095409053b695b28465326132b2818271527142715341b290927042702170b54095402130b384b0845074807390538672437180715071407132707310))).map Grid.toRows)
private def box27658_14_gram183_run0 : Option (Grid 12) := box27658_14_gram183_run0Rows.map Grid.ofRows
private theorem box27658_14_gram183_run0_eq : (box27658_14_gram179_right.bind (run row27658Orientation.signs 32 0xb296b621b296b621b296b193b621b2969174b1939870927097409540917492539053974095409053b695b28465326132b2818271527142715341b290927042702170b54095402130b384b0845074807390538672437180715071407132707310)) = box27658_14_gram183_run0 := by decide +kernel

private def box27658_14_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram183_run0.bind (run row27658Orientation.signs 16 0xb296b621b296b621b296b193b621b2969174b193987092709740954091749253))).map Grid.toRows)
private def box27658_14_gram183_run32 : Option (Grid 12) := box27658_14_gram183_run32Rows.map Grid.ofRows
private theorem box27658_14_gram183_run32_eq : (box27658_14_gram183_run0.bind (run row27658Orientation.signs 16 0xb296b621b296b621b296b193b621b2969174b193987092709740954091749253)) = box27658_14_gram183_run32 := by decide +kernel

private theorem box27658_14_gram183_run : box27658_14_gram179_right.bind (run row27658Orientation.signs 48 0xb296b621b296b621b296b193b621b2969174b1939870927097409540917492539053974095409053b695b28465326132b2818271527142715341b290927042702170b54095402130b384b0845074807390538672437180715071407132707310) = box27658_14_gram183_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0xb296b621b296b621b296b193b621b2969174b1939870927097409540917492539053974095409053b695b28465326132b2818271527142715341b290927042702170b54095402130b384b0845074807390538672437180715071407132707310 box27658_14_gram183_run0_eq (box27658_14_gram183_run32_eq)

private def box27658_14_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram183_run32 0 0 1 7 (-79859881670318) false).map Grid.toRows)
private def box27658_14_gram183_left : Option (Grid 12) := box27658_14_gram183_leftRows.map Grid.ofRows
private theorem box27658_14_gram183_left_eq : splitChild? row27658Orientation.signs box27658_14_gram183_run32 0 0 1 7 (-79859881670318) false = box27658_14_gram183_left := by decide +kernel

private def box27658_14_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram183_run32 0 0 1 7 (-79859881670318) true).map Grid.toRows)
private def box27658_14_gram183_right : Option (Grid 12) := box27658_14_gram183_rightRows.map Grid.ofRows
private theorem box27658_14_gram183_right_eq : splitChild? row27658Orientation.signs box27658_14_gram183_run32 0 0 1 7 (-79859881670318) true = box27658_14_gram183_right := by decide +kernel

private def box27658_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram183_left.bind (run row27658Orientation.signs 32 0x815385b281b2b5a2b1a2b182536282b165bab5a6b296b6a56395a2659265a165b284b593b19392536152b621b321b490954065bab296b6a5b2849174b593b193925390536152b621b49097409540853065ba6197b296b2849174b593b193b0839253905365325341b6214270974095406197b296b384b284b184b084917480739253905376326132847154714371827152714271807150714071b621327021707310))).map Grid.toRows)
private def box27658_14_gram184_run0 : Option (Grid 12) := box27658_14_gram184_run0Rows.map Grid.ofRows
private theorem box27658_14_gram184_run0_eq : (box27658_14_gram183_left.bind (run row27658Orientation.signs 32 0x815385b281b2b5a2b1a2b182536282b165bab5a6b296b6a56395a2659265a165b284b593b19392536152b621b321b490954065bab296b6a5b2849174b593b193925390536152b621b49097409540853065ba6197b296b2849174b593b193b0839253905365325341b6214270974095406197b296b384b284b184b084917480739253905376326132847154714371827152714271807150714071b621327021707310)) = box27658_14_gram184_run0 := by decide +kernel

private def box27658_14_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram184_run0.bind (run row27658Orientation.signs 32 0x815385b281b2b5a2b1a2b182536282b165bab5a6b296b6a56395a2659265a165b284b593b19392536152b621b321b490954065bab296b6a5b2849174b593b193925390536152b621b49097409540853065ba6197b296b2849174b593b193b0839253))).map Grid.toRows)
private def box27658_14_gram184_run32 : Option (Grid 12) := box27658_14_gram184_run32Rows.map Grid.ofRows
private theorem box27658_14_gram184_run32_eq : (box27658_14_gram184_run0.bind (run row27658Orientation.signs 32 0x815385b281b2b5a2b1a2b182536282b165bab5a6b296b6a56395a2659265a165b284b593b19392536152b621b321b490954065bab296b6a5b2849174b593b193925390536152b621b49097409540853065ba6197b296b2849174b593b193b0839253)) = box27658_14_gram184_run32 := by decide +kernel

private def box27658_14_gram184_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram184_run32.bind (run row27658Orientation.signs 17 0x815385b281b2b5a2b1a2b182536282b165bab5a6b296b6a56395a2659265a165b284))).map Grid.toRows)
private def box27658_14_gram184_run64 : Option (Grid 12) := box27658_14_gram184_run64Rows.map Grid.ofRows
private theorem box27658_14_gram184_run64_eq : (box27658_14_gram184_run32.bind (run row27658Orientation.signs 17 0x815385b281b2b5a2b1a2b182536282b165bab5a6b296b6a56395a2659265a165b284)) = box27658_14_gram184_run64 := by decide +kernel

private theorem box27658_14_gram184_run : box27658_14_gram183_left.bind (run row27658Orientation.signs 81 0x815385b281b2b5a2b1a2b182536282b165bab5a6b296b6a56395a2659265a165b284b593b19392536152b621b321b490954065bab296b6a5b2849174b593b193925390536152b621b49097409540853065ba6197b296b2849174b593b193b0839253905365325341b6214270974095406197b296b384b284b184b084917480739253905376326132847154714371827152714271807150714071b621327021707310) = box27658_14_gram184_run64 :=
  run_from_eq row27658Orientation.signs 32 49 0x815385b281b2b5a2b1a2b182536282b165bab5a6b296b6a56395a2659265a165b284b593b19392536152b621b321b490954065bab296b6a5b2849174b593b193925390536152b621b49097409540853065ba6197b296b2849174b593b193b0839253905365325341b6214270974095406197b296b384b284b184b084917480739253905376326132847154714371827152714271807150714071b621327021707310 box27658_14_gram184_run0_eq (run_from_eq row27658Orientation.signs 32 17 0x815385b281b2b5a2b1a2b182536282b165bab5a6b296b6a56395a2659265a165b284b593b19392536152b621b321b490954065bab296b6a5b2849174b593b193925390536152b621b49097409540853065ba6197b296b2849174b593b193b0839253 box27658_14_gram184_run32_eq (box27658_14_gram184_run64_eq))

def box27658_14_gram184 : Tree 12 := .close 81 0x815385b281b2b5a2b1a2b182536282b165bab5a6b296b6a56395a2659265a165b284b593b19392536152b621b321b490954065bab296b6a5b2849174b593b193925390536152b621b49097409540853065ba6197b296b2849174b593b193b0839253905365325341b6214270974095406197b296b384b284b184b084917480739253905376326132847154714371827152714271807150714071b621327021707310
private theorem box27658_14_gram184_checked : box27658_14_gram184.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram183_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram184_run (by decide +kernel)

private def box27658_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram183_right.bind (run row27658Orientation.signs 32 0xb1a2b182b132b296b6a5a2659265a165b5936152b281b621b321954065ba6197b296b1849174b593b193b683925390536532b281847182715341b321954086b9b296b184b683987386738173925390538632763284715471537143715271507140718621327021707310))).map Grid.toRows)
private def box27658_14_gram185_run0 : Option (Grid 12) := box27658_14_gram185_run0Rows.map Grid.ofRows
private theorem box27658_14_gram185_run0_eq : (box27658_14_gram183_right.bind (run row27658Orientation.signs 32 0xb1a2b182b132b296b6a5a2659265a165b5936152b281b621b321954065ba6197b296b1849174b593b193b683925390536532b281847182715341b321954086b9b296b184b683987386738173925390538632763284715471537143715271507140718621327021707310)) = box27658_14_gram185_run0 := by decide +kernel

private def box27658_14_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram185_run0.bind (run row27658Orientation.signs 21 0xb1a2b182b132b296b6a5a2659265a165b5936152b281b621b321954065ba6197b296b1849174b593b193))).map Grid.toRows)
private def box27658_14_gram185_run32 : Option (Grid 12) := box27658_14_gram185_run32Rows.map Grid.ofRows
private theorem box27658_14_gram185_run32_eq : (box27658_14_gram185_run0.bind (run row27658Orientation.signs 21 0xb1a2b182b132b296b6a5a2659265a165b5936152b281b621b321954065ba6197b296b1849174b593b193)) = box27658_14_gram185_run32 := by decide +kernel

private theorem box27658_14_gram185_run : box27658_14_gram183_right.bind (run row27658Orientation.signs 53 0xb1a2b182b132b296b6a5a2659265a165b5936152b281b621b321954065ba6197b296b1849174b593b193b683925390536532b281847182715341b321954086b9b296b184b683987386738173925390538632763284715471537143715271507140718621327021707310) = box27658_14_gram185_run32 :=
  run_from_eq row27658Orientation.signs 32 21 0xb1a2b182b132b296b6a5a2659265a165b5936152b281b621b321954065ba6197b296b1849174b593b193b683925390536532b281847182715341b321954086b9b296b184b683987386738173925390538632763284715471537143715271507140718621327021707310 box27658_14_gram185_run0_eq (box27658_14_gram185_run32_eq)

def box27658_14_gram185 : Tree 12 := .close 53 0xb1a2b182b132b296b6a5a2659265a165b5936152b281b621b321954065ba6197b296b1849174b593b193b683925390536532b281847182715341b321954086b9b296b184b683987386738173925390538632763284715471537143715271507140718621327021707310
private theorem box27658_14_gram185_checked : box27658_14_gram185.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram183_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram185_run (by decide +kernel)

def box27658_14_gram183 : Tree 12 := .split 48 0xb296b621b296b621b296b193b621b2969174b1939870927097409540917492539053974095409053b695b28465326132b2818271527142715341b290927042702170b54095402130b384b0845074807390538672437180715071407132707310 1 7 (-79859881670318) box27658_14_gram184 box27658_14_gram185
private theorem box27658_14_gram183_checked : box27658_14_gram183.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram179_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram183_run box27658_14_gram183_left_eq box27658_14_gram183_right_eq box27658_14_gram184_checked box27658_14_gram185_checked

def box27658_14_gram179 : Tree 12 := .split 16 0xb19391749740905395404071534142314031b384b08354714371807150717310 0 7 (108571306327939) box27658_14_gram180 box27658_14_gram183
private theorem box27658_14_gram179_checked : box27658_14_gram179.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram178_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram179_run box27658_14_gram179_left_eq box27658_14_gram179_right_eq box27658_14_gram180_checked box27658_14_gram183_checked

private def box27658_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram178_right.bind (run row27658Orientation.signs 25 0xb695b593b19395409130b3849053534143509540905350715341954091405074b28354714371827150714071425121707310))).map Grid.toRows)
private def box27658_14_gram186_run0 : Option (Grid 12) := box27658_14_gram186_run0Rows.map Grid.ofRows
private theorem box27658_14_gram186_run0_eq : (box27658_14_gram178_right.bind (run row27658Orientation.signs 25 0xb695b593b19395409130b3849053534143509540905350715341954091405074b28354714371827150714071425121707310)) = box27658_14_gram186_run0 := by decide +kernel

private theorem box27658_14_gram186_run : box27658_14_gram178_right.bind (run row27658Orientation.signs 25 0xb695b593b19395409130b3849053534143509540905350715341954091405074b28354714371827150714071425121707310) = box27658_14_gram186_run0 :=
  box27658_14_gram186_run0_eq

private def box27658_14_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram186_run0 0 0 0 7 (108571306327939) false).map Grid.toRows)
private def box27658_14_gram186_left : Option (Grid 12) := box27658_14_gram186_leftRows.map Grid.ofRows
private theorem box27658_14_gram186_left_eq : splitChild? row27658Orientation.signs box27658_14_gram186_run0 0 0 0 7 (108571306327939) false = box27658_14_gram186_left := by decide +kernel

private def box27658_14_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram186_run0 0 0 0 7 (108571306327939) true).map Grid.toRows)
private def box27658_14_gram186_right : Option (Grid 12) := box27658_14_gram186_rightRows.map Grid.ofRows
private theorem box27658_14_gram186_right_eq : splitChild? row27658Orientation.signs box27658_14_gram186_run0 0 0 0 7 (108571306327939) true = box27658_14_gram186_right := by decide +kernel

private def box27658_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram186_left.bind (run row27658Orientation.signs 32 0x108381b2b182813282b1b281b296b1849253b6428132b28184715341647082704270435095408130b29664938073607392539053763243715271427150714071327021707310))).map Grid.toRows)
private def box27658_14_gram187_run0 : Option (Grid 12) := box27658_14_gram187_run0Rows.map Grid.ofRows
private theorem box27658_14_gram187_run0_eq : (box27658_14_gram186_left.bind (run row27658Orientation.signs 32 0x108381b2b182813282b1b281b296b1849253b6428132b28184715341647082704270435095408130b29664938073607392539053763243715271427150714071327021707310)) = box27658_14_gram187_run0 := by decide +kernel

private def box27658_14_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram187_run0.bind (run row27658Orientation.signs 3 0x108381b2b182))).map Grid.toRows)
private def box27658_14_gram187_run32 : Option (Grid 12) := box27658_14_gram187_run32Rows.map Grid.ofRows
private theorem box27658_14_gram187_run32_eq : (box27658_14_gram187_run0.bind (run row27658Orientation.signs 3 0x108381b2b182)) = box27658_14_gram187_run32 := by decide +kernel

private theorem box27658_14_gram187_run : box27658_14_gram186_left.bind (run row27658Orientation.signs 35 0x108381b2b182813282b1b281b296b1849253b6428132b28184715341647082704270435095408130b29664938073607392539053763243715271427150714071327021707310) = box27658_14_gram187_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x108381b2b182813282b1b281b296b1849253b6428132b28184715341647082704270435095408130b29664938073607392539053763243715271427150714071327021707310 box27658_14_gram187_run0_eq (box27658_14_gram187_run32_eq)

def box27658_14_gram187 : Tree 12 := .close 35 0x108381b2b182813282b1b281b296b1849253b6428132b28184715341647082704270435095408130b29664938073607392539053763243715271427150714071327021707310
private theorem box27658_14_gram187_checked : box27658_14_gram187.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram186_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram187_run (by decide +kernel)

private def box27658_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram186_right.bind (run row27658Orientation.signs 32 0x21b8b2969265b184817484b281b2b48265bab2969265b593b193b683b281b32165bab593b193b6838621b32192709740954086b96197b2969174b19392539053b621b3219870984097409540b296b284b184917492539053b642b281847153418270427043509740954081306497b296807392539053763261324371527142718071507140713270217097407310))).map Grid.toRows)
private def box27658_14_gram188_run0 : Option (Grid 12) := box27658_14_gram188_run0Rows.map Grid.ofRows
private theorem box27658_14_gram188_run0_eq : (box27658_14_gram186_right.bind (run row27658Orientation.signs 32 0x21b8b2969265b184817484b281b2b48265bab2969265b593b193b683b281b32165bab593b193b6838621b32192709740954086b96197b2969174b19392539053b621b3219870984097409540b296b284b184917492539053b642b281847153418270427043509740954081306497b296807392539053763261324371527142718071507140713270217097407310)) = box27658_14_gram188_run0 := by decide +kernel

private def box27658_14_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram188_run0.bind (run row27658Orientation.signs 32 0x21b8b2969265b184817484b281b2b48265bab2969265b593b193b683b281b32165bab593b193b6838621b32192709740954086b96197b2969174b19392539053b621b3219870984097409540b296))).map Grid.toRows)
private def box27658_14_gram188_run32 : Option (Grid 12) := box27658_14_gram188_run32Rows.map Grid.ofRows
private theorem box27658_14_gram188_run32_eq : (box27658_14_gram188_run0.bind (run row27658Orientation.signs 32 0x21b8b2969265b184817484b281b2b48265bab2969265b593b193b683b281b32165bab593b193b6838621b32192709740954086b96197b2969174b19392539053b621b3219870984097409540b296)) = box27658_14_gram188_run32 := by decide +kernel

private def box27658_14_gram188_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram188_run32.bind (run row27658Orientation.signs 7 0x21b8b2969265b184817484b281b2))).map Grid.toRows)
private def box27658_14_gram188_run64 : Option (Grid 12) := box27658_14_gram188_run64Rows.map Grid.ofRows
private theorem box27658_14_gram188_run64_eq : (box27658_14_gram188_run32.bind (run row27658Orientation.signs 7 0x21b8b2969265b184817484b281b2)) = box27658_14_gram188_run64 := by decide +kernel

private theorem box27658_14_gram188_run : box27658_14_gram186_right.bind (run row27658Orientation.signs 71 0x21b8b2969265b184817484b281b2b48265bab2969265b593b193b683b281b32165bab593b193b6838621b32192709740954086b96197b2969174b19392539053b621b3219870984097409540b296b284b184917492539053b642b281847153418270427043509740954081306497b296807392539053763261324371527142718071507140713270217097407310) = box27658_14_gram188_run64 :=
  run_from_eq row27658Orientation.signs 32 39 0x21b8b2969265b184817484b281b2b48265bab2969265b593b193b683b281b32165bab593b193b6838621b32192709740954086b96197b2969174b19392539053b621b3219870984097409540b296b284b184917492539053b642b281847153418270427043509740954081306497b296807392539053763261324371527142718071507140713270217097407310 box27658_14_gram188_run0_eq (run_from_eq row27658Orientation.signs 32 7 0x21b8b2969265b184817484b281b2b48265bab2969265b593b193b683b281b32165bab593b193b6838621b32192709740954086b96197b2969174b19392539053b621b3219870984097409540b296 box27658_14_gram188_run32_eq (box27658_14_gram188_run64_eq))

def box27658_14_gram188 : Tree 12 := .close 71 0x21b8b2969265b184817484b281b2b48265bab2969265b593b193b683b281b32165bab593b193b6838621b32192709740954086b96197b2969174b19392539053b621b3219870984097409540b296b284b184917492539053b642b281847153418270427043509740954081306497b296807392539053763261324371527142718071507140713270217097407310
private theorem box27658_14_gram188_checked : box27658_14_gram188.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram186_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram188_run (by decide +kernel)

def box27658_14_gram186 : Tree 12 := .split 25 0xb695b593b19395409130b3849053534143509540905350715341954091405074b28354714371827150714071425121707310 0 7 (108571306327939) box27658_14_gram187 box27658_14_gram188
private theorem box27658_14_gram186_checked : box27658_14_gram186.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram178_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram186_run box27658_14_gram186_left_eq box27658_14_gram186_right_eq box27658_14_gram187_checked box27658_14_gram188_checked

def box27658_14_gram178 : Tree 12 := .split 11 0xb3849753403143509540213043718071507132707310 1 7 (-77171380648654) box27658_14_gram179 box27658_14_gram186
private theorem box27658_14_gram178_checked : box27658_14_gram178.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram170_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram178_run box27658_14_gram178_left_eq box27658_14_gram178_right_eq box27658_14_gram179_checked box27658_14_gram186_checked

def box27658_14_gram170 : Tree 12 := .split 1 0x5471 0 7 (103251776723324) box27658_14_gram171 box27658_14_gram178
theorem box27658_14_gram170_checked : box27658_14_gram170.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram142_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram170_run box27658_14_gram170_left_eq box27658_14_gram170_right_eq box27658_14_gram171_checked box27658_14_gram178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

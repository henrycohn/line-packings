module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

/-! # Gram checks for row 27658 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram135_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27658_7_gram145_run0 : Option (Grid 12) := box27658_7_gram145_run0Rows.map Grid.ofRows
private theorem box27658_7_gram145_run0_eq : (box27658_7_gram135_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_7_gram145_run0 := by decide +kernel

private theorem box27658_7_gram145_run : box27658_7_gram135_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_7_gram145_run0 :=
  box27658_7_gram145_run0_eq

private def box27658_7_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram145_run0 0 0 0 7 (124693494971135) false).map Grid.toRows)
private def box27658_7_gram145_left : Option (Grid 12) := box27658_7_gram145_leftRows.map Grid.ofRows
private theorem box27658_7_gram145_left_eq : splitChild? row27658Orientation.signs box27658_7_gram145_run0 0 0 0 7 (124693494971135) false = box27658_7_gram145_left := by decide +kernel

private def box27658_7_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram145_run0 0 0 0 7 (124693494971135) true).map Grid.toRows)
private def box27658_7_gram145_right : Option (Grid 12) := box27658_7_gram145_rightRows.map Grid.ofRows
private theorem box27658_7_gram145_right_eq : splitChild? row27658Orientation.signs box27658_7_gram145_run0 0 0 0 7 (124693494971135) true = box27658_7_gram145_right := by decide +kernel

private theorem box27658_7_gram146_run : box27658_7_gram145_left.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram145_left :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram145_left

private def box27658_7_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram145_left 0 0 1 7 (-73345692731867) false).map Grid.toRows)
private def box27658_7_gram146_left : Option (Grid 12) := box27658_7_gram146_leftRows.map Grid.ofRows
private theorem box27658_7_gram146_left_eq : splitChild? row27658Orientation.signs box27658_7_gram145_left 0 0 1 7 (-73345692731867) false = box27658_7_gram146_left := by decide +kernel

private def box27658_7_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram145_left 0 0 1 7 (-73345692731867) true).map Grid.toRows)
private def box27658_7_gram146_right : Option (Grid 12) := box27658_7_gram146_rightRows.map Grid.ofRows
private theorem box27658_7_gram146_right_eq : splitChild? row27658Orientation.signs box27658_7_gram145_left 0 0 1 7 (-73345692731867) true = box27658_7_gram146_right := by decide +kernel

private def box27658_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram146_left.bind (run row27658Orientation.signs 11 0x90539753534140319540b08354714371807150717310))).map Grid.toRows)
private def box27658_7_gram147_run0 : Option (Grid 12) := box27658_7_gram147_run0Rows.map Grid.ofRows
private theorem box27658_7_gram147_run0_eq : (box27658_7_gram146_left.bind (run row27658Orientation.signs 11 0x90539753534140319540b08354714371807150717310)) = box27658_7_gram147_run0 := by decide +kernel

private theorem box27658_7_gram147_run : box27658_7_gram146_left.bind (run row27658Orientation.signs 11 0x90539753534140319540b08354714371807150717310) = box27658_7_gram147_run0 :=
  box27658_7_gram147_run0_eq

private def box27658_7_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram147_run0 0 0 0 7 (118940889776782) false).map Grid.toRows)
private def box27658_7_gram147_left : Option (Grid 12) := box27658_7_gram147_leftRows.map Grid.ofRows
private theorem box27658_7_gram147_left_eq : splitChild? row27658Orientation.signs box27658_7_gram147_run0 0 0 0 7 (118940889776782) false = box27658_7_gram147_left := by decide +kernel

private def box27658_7_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram147_run0 0 0 0 7 (118940889776782) true).map Grid.toRows)
private def box27658_7_gram147_right : Option (Grid 12) := box27658_7_gram147_rightRows.map Grid.ofRows
private theorem box27658_7_gram147_right_eq : splitChild? row27658Orientation.signs box27658_7_gram147_run0 0 0 0 7 (118940889776782) true = box27658_7_gram147_right := by decide +kernel

private def box27658_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram147_left.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a59265b18492536152b650b740b540954065ba6097b084b6739053653284715271507153418270b1702170b7409740b540954081302130b384b0845074617380739053763253714371407132707310))).map Grid.toRows)
private def box27658_7_gram148_run0 : Option (Grid 12) := box27658_7_gram148_run0Rows.map Grid.ofRows
private theorem box27658_7_gram148_run0_eq : (box27658_7_gram147_left.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a59265b18492536152b650b740b540954065ba6097b084b6739053653284715271507153418270b1702170b7409740b540954081302130b384b0845074617380739053763253714371407132707310)) = box27658_7_gram148_run0 := by decide +kernel

private def box27658_7_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram148_run0.bind (run row27658Orientation.signs 11 0x21b8b296b176b6a59265b18492536152b650b740b540))).map Grid.toRows)
private def box27658_7_gram148_run32 : Option (Grid 12) := box27658_7_gram148_run32Rows.map Grid.ofRows
private theorem box27658_7_gram148_run32_eq : (box27658_7_gram148_run0.bind (run row27658Orientation.signs 11 0x21b8b296b176b6a59265b18492536152b650b740b540)) = box27658_7_gram148_run32 := by decide +kernel

private theorem box27658_7_gram148_run : box27658_7_gram147_left.bind (run row27658Orientation.signs 43 0x21b8b296b176b6a59265b18492536152b650b740b540954065ba6097b084b6739053653284715271507153418270b1702170b7409740b540954081302130b384b0845074617380739053763253714371407132707310) = box27658_7_gram148_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x21b8b296b176b6a59265b18492536152b650b740b540954065ba6097b084b6739053653284715271507153418270b1702170b7409740b540954081302130b384b0845074617380739053763253714371407132707310 box27658_7_gram148_run0_eq (box27658_7_gram148_run32_eq)

def box27658_7_gram148 : Tree 12 := .close 43 0x21b8b296b176b6a59265b18492536152b650b740b540954065ba6097b084b6739053653284715271507153418270b1702170b7409740b540954081302130b384b0845074617380739053763253714371407132707310
private theorem box27658_7_gram148_checked : box27658_7_gram148.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram147_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram148_run (by decide +kernel)

private def box27658_7_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram147_right.bind (run row27658Orientation.signs 15 0x954090539540b19390535341403142509540b38491744371507197407310))).map Grid.toRows)
private def box27658_7_gram149_run0 : Option (Grid 12) := box27658_7_gram149_run0Rows.map Grid.ofRows
private theorem box27658_7_gram149_run0_eq : (box27658_7_gram147_right.bind (run row27658Orientation.signs 15 0x954090539540b19390535341403142509540b38491744371507197407310)) = box27658_7_gram149_run0 := by decide +kernel

private theorem box27658_7_gram149_run : box27658_7_gram147_right.bind (run row27658Orientation.signs 15 0x954090539540b19390535341403142509540b38491744371507197407310) = box27658_7_gram149_run0 :=
  box27658_7_gram149_run0_eq

private def box27658_7_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram149_run0 0 0 1 7 (-76245642246261) false).map Grid.toRows)
private def box27658_7_gram149_left : Option (Grid 12) := box27658_7_gram149_leftRows.map Grid.ofRows
private theorem box27658_7_gram149_left_eq : splitChild? row27658Orientation.signs box27658_7_gram149_run0 0 0 1 7 (-76245642246261) false = box27658_7_gram149_left := by decide +kernel

private def box27658_7_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram149_run0 0 0 1 7 (-76245642246261) true).map Grid.toRows)
private def box27658_7_gram149_right : Option (Grid 12) := box27658_7_gram149_rightRows.map Grid.ofRows
private theorem box27658_7_gram149_right_eq : splitChild? row27658Orientation.signs box27658_7_gram149_run0 0 0 1 7 (-76245642246261) true = box27658_7_gram149_right := by decide +kernel

private def box27658_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram149_left.bind (run row27658Orientation.signs 32 0xb2a5a265b5935263b281827165bab5a6b296b376b176b6a5b69561752174b5936532b781b79092704270954065bab695b084b59352739053653240715341403197409540b384b1845273617390537632847154714371507132707310))).map Grid.toRows)
private def box27658_7_gram150_run0 : Option (Grid 12) := box27658_7_gram150_run0Rows.map Grid.ofRows
private theorem box27658_7_gram150_run0_eq : (box27658_7_gram149_left.bind (run row27658Orientation.signs 32 0xb2a5a265b5935263b281827165bab5a6b296b376b176b6a5b69561752174b5936532b781b79092704270954065bab695b084b59352739053653240715341403197409540b384b1845273617390537632847154714371507132707310)) = box27658_7_gram150_run0 := by decide +kernel

private def box27658_7_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram150_run0.bind (run row27658Orientation.signs 14 0xb2a5a265b5935263b281827165bab5a6b296b376b176b6a5b6956175))).map Grid.toRows)
private def box27658_7_gram150_run32 : Option (Grid 12) := box27658_7_gram150_run32Rows.map Grid.ofRows
private theorem box27658_7_gram150_run32_eq : (box27658_7_gram150_run0.bind (run row27658Orientation.signs 14 0xb2a5a265b5935263b281827165bab5a6b296b376b176b6a5b6956175)) = box27658_7_gram150_run32 := by decide +kernel

private theorem box27658_7_gram150_run : box27658_7_gram149_left.bind (run row27658Orientation.signs 46 0xb2a5a265b5935263b281827165bab5a6b296b376b176b6a5b69561752174b5936532b781b79092704270954065bab695b084b59352739053653240715341403197409540b384b1845273617390537632847154714371507132707310) = box27658_7_gram150_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0xb2a5a265b5935263b281827165bab5a6b296b376b176b6a5b69561752174b5936532b781b79092704270954065bab695b084b59352739053653240715341403197409540b384b1845273617390537632847154714371507132707310 box27658_7_gram150_run0_eq (box27658_7_gram150_run32_eq)

def box27658_7_gram150 : Tree 12 := .close 46 0xb2a5a265b5935263b281827165bab5a6b296b376b176b6a5b69561752174b5936532b781b79092704270954065bab695b084b59352739053653240715341403197409540b384b1845273617390537632847154714371507132707310
private theorem box27658_7_gram150_checked : box27658_7_gram150.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram149_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram150_run (by decide +kernel)

private def box27658_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram149_right.bind (run row27658Orientation.signs 32 0x32959265956352639253635252712170954065ba2174b593b673905353414270b7409540b384b084507480739053763284715471537143715071407132707310))).map Grid.toRows)
private def box27658_7_gram151_run0 : Option (Grid 12) := box27658_7_gram151_run0Rows.map Grid.ofRows
private theorem box27658_7_gram151_run0_eq : (box27658_7_gram149_right.bind (run row27658Orientation.signs 32 0x32959265956352639253635252712170954065ba2174b593b673905353414270b7409540b384b084507480739053763284715471537143715071407132707310)) = box27658_7_gram151_run0 := by decide +kernel

private theorem box27658_7_gram151_run : box27658_7_gram149_right.bind (run row27658Orientation.signs 32 0x32959265956352639253635252712170954065ba2174b593b673905353414270b7409540b384b084507480739053763284715471537143715071407132707310) = box27658_7_gram151_run0 :=
  box27658_7_gram151_run0_eq

def box27658_7_gram151 : Tree 12 := .close 32 0x32959265956352639253635252712170954065ba2174b593b673905353414270b7409540b384b084507480739053763284715471537143715071407132707310
private theorem box27658_7_gram151_checked : box27658_7_gram151.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram149_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram151_run (by decide +kernel)

def box27658_7_gram149 : Tree 12 := .split 15 0x954090539540b19390535341403142509540b38491744371507197407310 1 7 (-76245642246261) box27658_7_gram150 box27658_7_gram151
private theorem box27658_7_gram149_checked : box27658_7_gram149.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram147_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram149_run box27658_7_gram149_left_eq box27658_7_gram149_right_eq box27658_7_gram150_checked box27658_7_gram151_checked

def box27658_7_gram147 : Tree 12 := .split 11 0x90539753534140319540b08354714371807150717310 0 7 (118940889776782) box27658_7_gram148 box27658_7_gram149
private theorem box27658_7_gram147_checked : box27658_7_gram147.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram146_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram147_run box27658_7_gram147_left_eq box27658_7_gram147_right_eq box27658_7_gram148_checked box27658_7_gram149_checked

private def box27658_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram146_right.bind (run row27658Orientation.signs 32 0x91746132b28182712170974095406197b384217490535341b29092704270b170435097409540b0845074975342539053407140319540b0838073763254714371507132707310))).map Grid.toRows)
private def box27658_7_gram152_run0 : Option (Grid 12) := box27658_7_gram152_run0Rows.map Grid.ofRows
private theorem box27658_7_gram152_run0_eq : (box27658_7_gram146_right.bind (run row27658Orientation.signs 32 0x91746132b28182712170974095406197b384217490535341b29092704270b170435097409540b0845074975342539053407140319540b0838073763254714371507132707310)) = box27658_7_gram152_run0 := by decide +kernel

private def box27658_7_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram152_run0.bind (run row27658Orientation.signs 3 0x91746132b281))).map Grid.toRows)
private def box27658_7_gram152_run32 : Option (Grid 12) := box27658_7_gram152_run32Rows.map Grid.ofRows
private theorem box27658_7_gram152_run32_eq : (box27658_7_gram152_run0.bind (run row27658Orientation.signs 3 0x91746132b281)) = box27658_7_gram152_run32 := by decide +kernel

private theorem box27658_7_gram152_run : box27658_7_gram146_right.bind (run row27658Orientation.signs 35 0x91746132b28182712170974095406197b384217490535341b29092704270b170435097409540b0845074975342539053407140319540b0838073763254714371507132707310) = box27658_7_gram152_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x91746132b28182712170974095406197b384217490535341b29092704270b170435097409540b0845074975342539053407140319540b0838073763254714371507132707310 box27658_7_gram152_run0_eq (box27658_7_gram152_run32_eq)

private def box27658_7_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram152_run32 0 0 0 7 (118940889776782) false).map Grid.toRows)
private def box27658_7_gram152_left : Option (Grid 12) := box27658_7_gram152_leftRows.map Grid.ofRows
private theorem box27658_7_gram152_left_eq : splitChild? row27658Orientation.signs box27658_7_gram152_run32 0 0 0 7 (118940889776782) false = box27658_7_gram152_left := by decide +kernel

private def box27658_7_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram152_run32 0 0 0 7 (118940889776782) true).map Grid.toRows)
private def box27658_7_gram152_right : Option (Grid 12) := box27658_7_gram152_rightRows.map Grid.ofRows
private theorem box27658_7_gram152_right_eq : splitChild? row27658Orientation.signs box27658_7_gram152_run32 0 0 0 7 (118940889776782) true = box27658_7_gram152_right := by decide +kernel

private def box27658_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram152_left.bind (run row27658Orientation.signs 32 0x21b8b296b18492538132847182715341b62143509540b296b284b184b19392539053b643813261326471437182715271427150714071532142703270917021707310))).map Grid.toRows)
private def box27658_7_gram153_run0 : Option (Grid 12) := box27658_7_gram153_run0Rows.map Grid.ofRows
private theorem box27658_7_gram153_run0_eq : (box27658_7_gram152_left.bind (run row27658Orientation.signs 32 0x21b8b296b18492538132847182715341b62143509540b296b284b184b19392539053b643813261326471437182715271427150714071532142703270917021707310)) = box27658_7_gram153_run0 := by decide +kernel

private def box27658_7_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram153_run0.bind (run row27658Orientation.signs 1 0x21b8))).map Grid.toRows)
private def box27658_7_gram153_run32 : Option (Grid 12) := box27658_7_gram153_run32Rows.map Grid.ofRows
private theorem box27658_7_gram153_run32_eq : (box27658_7_gram153_run0.bind (run row27658Orientation.signs 1 0x21b8)) = box27658_7_gram153_run32 := by decide +kernel

private theorem box27658_7_gram153_run : box27658_7_gram152_left.bind (run row27658Orientation.signs 33 0x21b8b296b18492538132847182715341b62143509540b296b284b184b19392539053b643813261326471437182715271427150714071532142703270917021707310) = box27658_7_gram153_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x21b8b296b18492538132847182715341b62143509540b296b284b184b19392539053b643813261326471437182715271427150714071532142703270917021707310 box27658_7_gram153_run0_eq (box27658_7_gram153_run32_eq)

def box27658_7_gram153 : Tree 12 := .close 33 0x21b8b296b18492538132847182715341b62143509540b296b284b184b19392539053b643813261326471437182715271427150714071532142703270917021707310
private theorem box27658_7_gram153_checked : box27658_7_gram153.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram152_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram153_run (by decide +kernel)

private def box27658_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram152_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a561759265b184b740b640b540954065ba64976097b084b193b67392539053847164718271b7409740b540b384b0845074807360727632653281326132437182715271807150714071327021707310))).map Grid.toRows)
private def box27658_7_gram154_run0 : Option (Grid 12) := box27658_7_gram154_run0Rows.map Grid.ofRows
private theorem box27658_7_gram154_run0_eq : (box27658_7_gram152_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a561759265b184b740b640b540954065ba64976097b084b193b67392539053847164718271b7409740b540b384b0845074807360727632653281326132437182715271807150714071327021707310)) = box27658_7_gram154_run0 := by decide +kernel

private def box27658_7_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram154_run0.bind (run row27658Orientation.signs 11 0x21b8b296b176b6a561759265b184b740b640b5409540))).map Grid.toRows)
private def box27658_7_gram154_run32 : Option (Grid 12) := box27658_7_gram154_run32Rows.map Grid.ofRows
private theorem box27658_7_gram154_run32_eq : (box27658_7_gram154_run0.bind (run row27658Orientation.signs 11 0x21b8b296b176b6a561759265b184b740b640b5409540)) = box27658_7_gram154_run32 := by decide +kernel

private theorem box27658_7_gram154_run : box27658_7_gram152_right.bind (run row27658Orientation.signs 43 0x21b8b296b176b6a561759265b184b740b640b540954065ba64976097b084b193b67392539053847164718271b7409740b540b384b0845074807360727632653281326132437182715271807150714071327021707310) = box27658_7_gram154_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x21b8b296b176b6a561759265b184b740b640b540954065ba64976097b084b193b67392539053847164718271b7409740b540b384b0845074807360727632653281326132437182715271807150714071327021707310 box27658_7_gram154_run0_eq (box27658_7_gram154_run32_eq)

def box27658_7_gram154 : Tree 12 := .close 43 0x21b8b296b176b6a561759265b184b740b640b540954065ba64976097b084b193b67392539053847164718271b7409740b540b384b0845074807360727632653281326132437182715271807150714071327021707310
private theorem box27658_7_gram154_checked : box27658_7_gram154.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram152_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram154_run (by decide +kernel)

def box27658_7_gram152 : Tree 12 := .split 35 0x91746132b28182712170974095406197b384217490535341b29092704270b170435097409540b0845074975342539053407140319540b0838073763254714371507132707310 0 7 (118940889776782) box27658_7_gram153 box27658_7_gram154
private theorem box27658_7_gram152_checked : box27658_7_gram152.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram146_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram152_run box27658_7_gram152_left_eq box27658_7_gram152_right_eq box27658_7_gram153_checked box27658_7_gram154_checked

def box27658_7_gram146 : Tree 12 := .split 0 0x0 1 7 (-73345692731867) box27658_7_gram147 box27658_7_gram152
private theorem box27658_7_gram146_checked : box27658_7_gram146.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram145_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram146_run box27658_7_gram146_left_eq box27658_7_gram146_right_eq box27658_7_gram147_checked box27658_7_gram152_checked

private def box27658_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram145_right.bind (run row27658Orientation.signs 14 0x534140314350954040314350b0838672763243718071507132707310))).map Grid.toRows)
private def box27658_7_gram155_run0 : Option (Grid 12) := box27658_7_gram155_run0Rows.map Grid.ofRows
private theorem box27658_7_gram155_run0_eq : (box27658_7_gram145_right.bind (run row27658Orientation.signs 14 0x534140314350954040314350b0838672763243718071507132707310)) = box27658_7_gram155_run0 := by decide +kernel

private theorem box27658_7_gram155_run : box27658_7_gram145_right.bind (run row27658Orientation.signs 14 0x534140314350954040314350b0838672763243718071507132707310) = box27658_7_gram155_run0 :=
  box27658_7_gram155_run0_eq

private def box27658_7_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram155_run0 0 0 1 7 (-73345692731867) false).map Grid.toRows)
private def box27658_7_gram155_left : Option (Grid 12) := box27658_7_gram155_leftRows.map Grid.ofRows
private theorem box27658_7_gram155_left_eq : splitChild? row27658Orientation.signs box27658_7_gram155_run0 0 0 1 7 (-73345692731867) false = box27658_7_gram155_left := by decide +kernel

private def box27658_7_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram155_run0 0 0 1 7 (-73345692731867) true).map Grid.toRows)
private def box27658_7_gram155_right : Option (Grid 12) := box27658_7_gram155_rightRows.map Grid.ofRows
private theorem box27658_7_gram155_right_eq : splitChild? row27658Orientation.signs box27658_7_gram155_run0 0 0 1 7 (-73345692731867) true = box27658_7_gram155_right := by decide +kernel

private def box27658_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram155_left.bind (run row27658Orientation.signs 32 0xb19365bab695b590954065bab6959053b5909840954090539540914065bab69590536532b5909540b184b084527397539053534140319540617390538471547143718071507132707310))).map Grid.toRows)
private def box27658_7_gram156_run0 : Option (Grid 12) := box27658_7_gram156_run0Rows.map Grid.ofRows
private theorem box27658_7_gram156_run0_eq : (box27658_7_gram155_left.bind (run row27658Orientation.signs 32 0xb19365bab695b590954065bab6959053b5909840954090539540914065bab69590536532b5909540b184b084527397539053534140319540617390538471547143718071507132707310)) = box27658_7_gram156_run0 := by decide +kernel

private def box27658_7_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram156_run0.bind (run row27658Orientation.signs 5 0xb19365bab695b5909540))).map Grid.toRows)
private def box27658_7_gram156_run32 : Option (Grid 12) := box27658_7_gram156_run32Rows.map Grid.ofRows
private theorem box27658_7_gram156_run32_eq : (box27658_7_gram156_run0.bind (run row27658Orientation.signs 5 0xb19365bab695b5909540)) = box27658_7_gram156_run32 := by decide +kernel

private theorem box27658_7_gram156_run : box27658_7_gram155_left.bind (run row27658Orientation.signs 37 0xb19365bab695b590954065bab6959053b5909840954090539540914065bab69590536532b5909540b184b084527397539053534140319540617390538471547143718071507132707310) = box27658_7_gram156_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb19365bab695b590954065bab6959053b5909840954090539540914065bab69590536532b5909540b184b084527397539053534140319540617390538471547143718071507132707310 box27658_7_gram156_run0_eq (box27658_7_gram156_run32_eq)

private def box27658_7_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram156_run32 0 0 0 7 (130446100165488) false).map Grid.toRows)
private def box27658_7_gram156_left : Option (Grid 12) := box27658_7_gram156_leftRows.map Grid.ofRows
private theorem box27658_7_gram156_left_eq : splitChild? row27658Orientation.signs box27658_7_gram156_run32 0 0 0 7 (130446100165488) false = box27658_7_gram156_left := by decide +kernel

private def box27658_7_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram156_run32 0 0 0 7 (130446100165488) true).map Grid.toRows)
private def box27658_7_gram156_right : Option (Grid 12) := box27658_7_gram156_rightRows.map Grid.ofRows
private theorem box27658_7_gram156_right_eq : splitChild? row27658Orientation.signs box27658_7_gram156_run32 0 0 0 7 (130446100165488) true = box27658_7_gram156_right := by decide +kernel

private def box27658_7_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram156_left.bind (run row27658Orientation.signs 32 0x7062765165ba61b8b187b5a6b176b6a56175b684b7636053b78186716471b790b590954065ba86b964b961b9b5a6b6a5b695b084b1936532403165bab695b38491745273763265326132437198703270217097407310))).map Grid.toRows)
private def box27658_7_gram157_run0 : Option (Grid 12) := box27658_7_gram157_run0Rows.map Grid.ofRows
private theorem box27658_7_gram157_run0_eq : (box27658_7_gram156_left.bind (run row27658Orientation.signs 32 0x7062765165ba61b8b187b5a6b176b6a56175b684b7636053b78186716471b790b590954065ba86b964b961b9b5a6b6a5b695b084b1936532403165bab695b38491745273763265326132437198703270217097407310)) = box27658_7_gram157_run0 := by decide +kernel

private def box27658_7_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram157_run0.bind (run row27658Orientation.signs 11 0x7062765165ba61b8b187b5a6b176b6a56175b684b763))).map Grid.toRows)
private def box27658_7_gram157_run32 : Option (Grid 12) := box27658_7_gram157_run32Rows.map Grid.ofRows
private theorem box27658_7_gram157_run32_eq : (box27658_7_gram157_run0.bind (run row27658Orientation.signs 11 0x7062765165ba61b8b187b5a6b176b6a56175b684b763)) = box27658_7_gram157_run32 := by decide +kernel

private theorem box27658_7_gram157_run : box27658_7_gram156_left.bind (run row27658Orientation.signs 43 0x7062765165ba61b8b187b5a6b176b6a56175b684b7636053b78186716471b790b590954065ba86b964b961b9b5a6b6a5b695b084b1936532403165bab695b38491745273763265326132437198703270217097407310) = box27658_7_gram157_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x7062765165ba61b8b187b5a6b176b6a56175b684b7636053b78186716471b790b590954065ba86b964b961b9b5a6b6a5b695b084b1936532403165bab695b38491745273763265326132437198703270217097407310 box27658_7_gram157_run0_eq (box27658_7_gram157_run32_eq)

def box27658_7_gram157 : Tree 12 := .close 43 0x7062765165ba61b8b187b5a6b176b6a56175b684b7636053b78186716471b790b590954065ba86b964b961b9b5a6b6a5b695b084b1936532403165bab695b38491745273763265326132437198703270217097407310
private theorem box27658_7_gram157_checked : box27658_7_gram157.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram156_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram157_run (by decide +kernel)

private def box27658_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram156_right.bind (run row27658Orientation.signs 16 0xb2a5a265b284827352736532b281827152714231b29092703270217097407310))).map Grid.toRows)
private def box27658_7_gram158_run0 : Option (Grid 12) := box27658_7_gram158_run0Rows.map Grid.ofRows
private theorem box27658_7_gram158_run0_eq : (box27658_7_gram156_right.bind (run row27658Orientation.signs 16 0xb2a5a265b284827352736532b281827152714231b29092703270217097407310)) = box27658_7_gram158_run0 := by decide +kernel

private theorem box27658_7_gram158_run : box27658_7_gram156_right.bind (run row27658Orientation.signs 16 0xb2a5a265b284827352736532b281827152714231b29092703270217097407310) = box27658_7_gram158_run0 :=
  box27658_7_gram158_run0_eq

def box27658_7_gram158 : Tree 12 := .close 16 0xb2a5a265b284827352736532b281827152714231b29092703270217097407310
private theorem box27658_7_gram158_checked : box27658_7_gram158.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram156_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram158_run (by decide +kernel)

def box27658_7_gram156 : Tree 12 := .split 37 0xb19365bab695b590954065bab6959053b5909840954090539540914065bab69590536532b5909540b184b084527397539053534140319540617390538471547143718071507132707310 0 7 (130446100165488) box27658_7_gram157 box27658_7_gram158
private theorem box27658_7_gram156_checked : box27658_7_gram156.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram155_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram156_run box27658_7_gram156_left_eq box27658_7_gram156_right_eq box27658_7_gram157_checked box27658_7_gram158_checked

private def box27658_7_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram155_right.bind (run row27658Orientation.signs 18 0xb184b193954091409174905353414031425097409540b384905385718471547143715071))).map Grid.toRows)
private def box27658_7_gram159_run0 : Option (Grid 12) := box27658_7_gram159_run0Rows.map Grid.ofRows
private theorem box27658_7_gram159_run0_eq : (box27658_7_gram155_right.bind (run row27658Orientation.signs 18 0xb184b193954091409174905353414031425097409540b384905385718471547143715071)) = box27658_7_gram159_run0 := by decide +kernel

private theorem box27658_7_gram159_run : box27658_7_gram155_right.bind (run row27658Orientation.signs 18 0xb184b193954091409174905353414031425097409540b384905385718471547143715071) = box27658_7_gram159_run0 :=
  box27658_7_gram159_run0_eq

private def box27658_7_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram159_run0 0 0 0 7 (130446100165488) false).map Grid.toRows)
private def box27658_7_gram159_left : Option (Grid 12) := box27658_7_gram159_leftRows.map Grid.ofRows
private theorem box27658_7_gram159_left_eq : splitChild? row27658Orientation.signs box27658_7_gram159_run0 0 0 0 7 (130446100165488) false = box27658_7_gram159_left := by decide +kernel

private def box27658_7_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram159_run0 0 0 0 7 (130446100165488) true).map Grid.toRows)
private def box27658_7_gram159_right : Option (Grid 12) := box27658_7_gram159_rightRows.map Grid.ofRows
private theorem box27658_7_gram159_right_eq : splitChild? row27658Orientation.signs box27658_7_gram159_run0 0 0 0 7 (130446100165488) true = box27658_7_gram159_right := by decide +kernel

private def box27658_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram159_left.bind (run row27658Orientation.signs 3 0x403143717310))).map Grid.toRows)
private def box27658_7_gram160_run0 : Option (Grid 12) := box27658_7_gram160_run0Rows.map Grid.ofRows
private theorem box27658_7_gram160_run0_eq : (box27658_7_gram159_left.bind (run row27658Orientation.signs 3 0x403143717310)) = box27658_7_gram160_run0 := by decide +kernel

private theorem box27658_7_gram160_run : box27658_7_gram159_left.bind (run row27658Orientation.signs 3 0x403143717310) = box27658_7_gram160_run0 :=
  box27658_7_gram160_run0_eq

private def box27658_7_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram160_run0 0 0 1 7 (-70445743217473) false).map Grid.toRows)
private def box27658_7_gram160_left : Option (Grid 12) := box27658_7_gram160_leftRows.map Grid.ofRows
private theorem box27658_7_gram160_left_eq : splitChild? row27658Orientation.signs box27658_7_gram160_run0 0 0 1 7 (-70445743217473) false = box27658_7_gram160_left := by decide +kernel

private def box27658_7_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram160_run0 0 0 1 7 (-70445743217473) true).map Grid.toRows)
private def box27658_7_gram160_right : Option (Grid 12) := box27658_7_gram160_rightRows.map Grid.ofRows
private theorem box27658_7_gram160_right_eq : splitChild? row27658Orientation.signs box27658_7_gram160_run0 0 0 1 7 (-70445743217473) true = box27658_7_gram160_right := by decide +kernel

private def box27658_7_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram160_left.bind (run row27658Orientation.signs 32 0x86b9b6a565bab69598756471b5909740954065ba90538671b590954021749053427098409540b084b673905365326132b78153414031b7909740b384b184b084617390537632857184715471437180715071327021707310))).map Grid.toRows)
private def box27658_7_gram161_run0 : Option (Grid 12) := box27658_7_gram161_run0Rows.map Grid.ofRows
private theorem box27658_7_gram161_run0_eq : (box27658_7_gram160_left.bind (run row27658Orientation.signs 32 0x86b9b6a565bab69598756471b5909740954065ba90538671b590954021749053427098409540b084b673905365326132b78153414031b7909740b384b184b084617390537632857184715471437180715071327021707310)) = box27658_7_gram161_run0 := by decide +kernel

private def box27658_7_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram161_run0.bind (run row27658Orientation.signs 12 0x86b9b6a565bab69598756471b5909740954065ba90538671))).map Grid.toRows)
private def box27658_7_gram161_run32 : Option (Grid 12) := box27658_7_gram161_run32Rows.map Grid.ofRows
private theorem box27658_7_gram161_run32_eq : (box27658_7_gram161_run0.bind (run row27658Orientation.signs 12 0x86b9b6a565bab69598756471b5909740954065ba90538671)) = box27658_7_gram161_run32 := by decide +kernel

private theorem box27658_7_gram161_run : box27658_7_gram160_left.bind (run row27658Orientation.signs 44 0x86b9b6a565bab69598756471b5909740954065ba90538671b590954021749053427098409540b084b673905365326132b78153414031b7909740b384b184b084617390537632857184715471437180715071327021707310) = box27658_7_gram161_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0x86b9b6a565bab69598756471b5909740954065ba90538671b590954021749053427098409540b084b673905365326132b78153414031b7909740b384b184b084617390537632857184715471437180715071327021707310 box27658_7_gram161_run0_eq (box27658_7_gram161_run32_eq)

private def box27658_7_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram161_run32 0 0 0 7 (127569797568311) false).map Grid.toRows)
private def box27658_7_gram161_left : Option (Grid 12) := box27658_7_gram161_leftRows.map Grid.ofRows
private theorem box27658_7_gram161_left_eq : splitChild? row27658Orientation.signs box27658_7_gram161_run32 0 0 0 7 (127569797568311) false = box27658_7_gram161_left := by decide +kernel

private def box27658_7_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram161_run32 0 0 0 7 (127569797568311) true).map Grid.toRows)
private def box27658_7_gram161_right : Option (Grid 12) := box27658_7_gram161_rightRows.map Grid.ofRows
private theorem box27658_7_gram161_right_eq : splitChild? row27658Orientation.signs box27658_7_gram161_run32 0 0 0 7 (127569797568311) true = box27658_7_gram161_right := by decide +kernel

private def box27658_7_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram161_left.bind (run row27658Orientation.signs 24 0x81b6b186b176b6a56175b684b593b683b673867365738173863276326432613253714371827142318270327021707310))).map Grid.toRows)
private def box27658_7_gram162_run0 : Option (Grid 12) := box27658_7_gram162_run0Rows.map Grid.ofRows
private theorem box27658_7_gram162_run0_eq : (box27658_7_gram161_left.bind (run row27658Orientation.signs 24 0x81b6b186b176b6a56175b684b593b683b673867365738173863276326432613253714371827142318270327021707310)) = box27658_7_gram162_run0 := by decide +kernel

private theorem box27658_7_gram162_run : box27658_7_gram161_left.bind (run row27658Orientation.signs 24 0x81b6b186b176b6a56175b684b593b683b673867365738173863276326432613253714371827142318270327021707310) = box27658_7_gram162_run0 :=
  box27658_7_gram162_run0_eq

def box27658_7_gram162 : Tree 12 := .close 24 0x81b6b186b176b6a56175b684b593b683b673867365738173863276326432613253714371827142318270327021707310
private theorem box27658_7_gram162_checked : box27658_7_gram162.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram161_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram162_run (by decide +kernel)

private def box27658_7_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram161_right.bind (run row27658Orientation.signs 19 0xb186b176b6a586756175b5936532613265ba86b9b5a6b376b6a5b67352737632653232707310))).map Grid.toRows)
private def box27658_7_gram163_run0 : Option (Grid 12) := box27658_7_gram163_run0Rows.map Grid.ofRows
private theorem box27658_7_gram163_run0_eq : (box27658_7_gram161_right.bind (run row27658Orientation.signs 19 0xb186b176b6a586756175b5936532613265ba86b9b5a6b376b6a5b67352737632653232707310)) = box27658_7_gram163_run0 := by decide +kernel

private theorem box27658_7_gram163_run : box27658_7_gram161_right.bind (run row27658Orientation.signs 19 0xb186b176b6a586756175b5936532613265ba86b9b5a6b376b6a5b67352737632653232707310) = box27658_7_gram163_run0 :=
  box27658_7_gram163_run0_eq

def box27658_7_gram163 : Tree 12 := .close 19 0xb186b176b6a586756175b5936532613265ba86b9b5a6b376b6a5b67352737632653232707310
private theorem box27658_7_gram163_checked : box27658_7_gram163.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram161_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram163_run (by decide +kernel)

def box27658_7_gram161 : Tree 12 := .split 44 0x86b9b6a565bab69598756471b5909740954065ba90538671b590954021749053427098409540b084b673905365326132b78153414031b7909740b384b184b084617390537632857184715471437180715071327021707310 0 7 (127569797568311) box27658_7_gram162 box27658_7_gram163
private theorem box27658_7_gram161_checked : box27658_7_gram161.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram160_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram161_run box27658_7_gram161_left_eq box27658_7_gram161_right_eq box27658_7_gram162_checked box27658_7_gram163_checked

private def box27658_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram160_right.bind (run row27658Orientation.signs 31 0xb2a5a265b2845263653282715271b590217065ba2174b67390535341b590b2904270b7409540b384b0845074807392539053763284715471407132707310))).map Grid.toRows)
private def box27658_7_gram164_run0 : Option (Grid 12) := box27658_7_gram164_run0Rows.map Grid.ofRows
private theorem box27658_7_gram164_run0_eq : (box27658_7_gram160_right.bind (run row27658Orientation.signs 31 0xb2a5a265b2845263653282715271b590217065ba2174b67390535341b590b2904270b7409540b384b0845074807392539053763284715471407132707310)) = box27658_7_gram164_run0 := by decide +kernel

private theorem box27658_7_gram164_run : box27658_7_gram160_right.bind (run row27658Orientation.signs 31 0xb2a5a265b2845263653282715271b590217065ba2174b67390535341b590b2904270b7409540b384b0845074807392539053763284715471407132707310) = box27658_7_gram164_run0 :=
  box27658_7_gram164_run0_eq

def box27658_7_gram164 : Tree 12 := .close 31 0xb2a5a265b2845263653282715271b590217065ba2174b67390535341b590b2904270b7409540b384b0845074807392539053763284715471407132707310
private theorem box27658_7_gram164_checked : box27658_7_gram164.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram160_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram164_run (by decide +kernel)

def box27658_7_gram160 : Tree 12 := .split 3 0x403143717310 1 7 (-70445743217473) box27658_7_gram161 box27658_7_gram164
private theorem box27658_7_gram160_checked : box27658_7_gram160.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram159_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram160_run box27658_7_gram160_left_eq box27658_7_gram160_right_eq box27658_7_gram161_checked box27658_7_gram164_checked

private def box27658_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram159_right.bind (run row27658Orientation.signs 32 0xb186b176b6a586756175b593b19365ba86b9b5a6b376b6a5b69591746532b781b790b590984097409540914065bab695b084527390536532867153414031b5909540b08461739053763243718071507132707310))).map Grid.toRows)
private def box27658_7_gram165_run0 : Option (Grid 12) := box27658_7_gram165_run0Rows.map Grid.ofRows
private theorem box27658_7_gram165_run0_eq : (box27658_7_gram159_right.bind (run row27658Orientation.signs 32 0xb186b176b6a586756175b593b19365ba86b9b5a6b376b6a5b69591746532b781b790b590984097409540914065bab695b084527390536532867153414031b5909540b08461739053763243718071507132707310)) = box27658_7_gram165_run0 := by decide +kernel

private def box27658_7_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram165_run0.bind (run row27658Orientation.signs 10 0xb186b176b6a586756175b593b19365ba86b9b5a6))).map Grid.toRows)
private def box27658_7_gram165_run32 : Option (Grid 12) := box27658_7_gram165_run32Rows.map Grid.ofRows
private theorem box27658_7_gram165_run32_eq : (box27658_7_gram165_run0.bind (run row27658Orientation.signs 10 0xb186b176b6a586756175b593b19365ba86b9b5a6)) = box27658_7_gram165_run32 := by decide +kernel

private theorem box27658_7_gram165_run : box27658_7_gram159_right.bind (run row27658Orientation.signs 42 0xb186b176b6a586756175b593b19365ba86b9b5a6b376b6a5b69591746532b781b790b590984097409540914065bab695b084527390536532867153414031b5909540b08461739053763243718071507132707310) = box27658_7_gram165_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0xb186b176b6a586756175b593b19365ba86b9b5a6b376b6a5b69591746532b781b790b590984097409540914065bab695b084527390536532867153414031b5909540b08461739053763243718071507132707310 box27658_7_gram165_run0_eq (box27658_7_gram165_run32_eq)

def box27658_7_gram165 : Tree 12 := .close 42 0xb186b176b6a586756175b593b19365ba86b9b5a6b376b6a5b69591746532b781b790b590984097409540914065bab695b084527390536532867153414031b5909540b08461739053763243718071507132707310
private theorem box27658_7_gram165_checked : box27658_7_gram165.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram159_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram165_run (by decide +kernel)

def box27658_7_gram159 : Tree 12 := .split 18 0xb184b193954091409174905353414031425097409540b384905385718471547143715071 0 7 (130446100165488) box27658_7_gram160 box27658_7_gram165
private theorem box27658_7_gram159_checked : box27658_7_gram159.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram155_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram159_run box27658_7_gram159_left_eq box27658_7_gram159_right_eq box27658_7_gram160_checked box27658_7_gram165_checked

def box27658_7_gram155 : Tree 12 := .split 14 0x534140314350954040314350b0838672763243718071507132707310 1 7 (-73345692731867) box27658_7_gram156 box27658_7_gram159
private theorem box27658_7_gram155_checked : box27658_7_gram155.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram145_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram155_run box27658_7_gram155_left_eq box27658_7_gram155_right_eq box27658_7_gram156_checked box27658_7_gram159_checked

def box27658_7_gram145 : Tree 12 := .split 1 0x5471 0 7 (124693494971135) box27658_7_gram146 box27658_7_gram155
theorem box27658_7_gram145_checked : box27658_7_gram145.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram135_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram145_run box27658_7_gram145_left_eq box27658_7_gram145_right_eq box27658_7_gram146_checked box27658_7_gram155_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

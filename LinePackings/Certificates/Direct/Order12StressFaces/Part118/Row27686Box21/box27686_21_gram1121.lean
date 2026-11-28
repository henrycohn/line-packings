module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1115_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_21_gram1121_run0 : Option (Grid 12) := box27686_21_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1121_run0_eq : (box27686_21_gram1115_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_21_gram1121_run0 := by decide +kernel

private theorem box27686_21_gram1121_run : box27686_21_gram1115_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_21_gram1121_run0 :=
  box27686_21_gram1121_run0_eq

private def box27686_21_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1121_run0 0 0 1 10 (82107188418114) false).map Grid.toRows)
private def box27686_21_gram1121_left : Option (Grid 12) := box27686_21_gram1121_leftRows.map Grid.ofRows
private theorem box27686_21_gram1121_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1121_run0 0 0 1 10 (82107188418114) false = box27686_21_gram1121_left := by decide +kernel

private def box27686_21_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1121_run0 0 0 1 10 (82107188418114) true).map Grid.toRows)
private def box27686_21_gram1121_right : Option (Grid 12) := box27686_21_gram1121_rightRows.map Grid.ofRows
private theorem box27686_21_gram1121_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1121_run0 0 0 1 10 (82107188418114) true = box27686_21_gram1121_right := by decide +kernel

private def box27686_21_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1121_left.bind (run row27686Orientation.signs 11 0x7653637276536372a08154718173a073807387a175a1))).map Grid.toRows)
private def box27686_21_gram1122_run0 : Option (Grid 12) := box27686_21_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1122_run0_eq : (box27686_21_gram1121_left.bind (run row27686Orientation.signs 11 0x7653637276536372a08154718173a073807387a175a1)) = box27686_21_gram1122_run0 := by decide +kernel

private theorem box27686_21_gram1122_run : box27686_21_gram1121_left.bind (run row27686Orientation.signs 11 0x7653637276536372a08154718173a073807387a175a1) = box27686_21_gram1122_run0 :=
  box27686_21_gram1122_run0_eq

private def box27686_21_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1122_run0 0 0 3 7 (106995350528191) false).map Grid.toRows)
private def box27686_21_gram1122_left : Option (Grid 12) := box27686_21_gram1122_leftRows.map Grid.ofRows
private theorem box27686_21_gram1122_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1122_run0 0 0 3 7 (106995350528191) false = box27686_21_gram1122_left := by decide +kernel

private def box27686_21_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1122_run0 0 0 3 7 (106995350528191) true).map Grid.toRows)
private def box27686_21_gram1122_right : Option (Grid 12) := box27686_21_gram1122_rightRows.map Grid.ofRows
private theorem box27686_21_gram1122_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1122_run0 0 0 3 7 (106995350528191) true = box27686_21_gram1122_right := by decide +kernel

private def box27686_21_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1122_left.bind (run row27686Orientation.signs 19 0x849098308173217380737653637287a140515031327084735073765363726072537170313270))).map Grid.toRows)
private def box27686_21_gram1123_run0 : Option (Grid 12) := box27686_21_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1123_run0_eq : (box27686_21_gram1122_left.bind (run row27686Orientation.signs 19 0x849098308173217380737653637287a140515031327084735073765363726072537170313270)) = box27686_21_gram1123_run0 := by decide +kernel

private theorem box27686_21_gram1123_run : box27686_21_gram1122_left.bind (run row27686Orientation.signs 19 0x849098308173217380737653637287a140515031327084735073765363726072537170313270) = box27686_21_gram1123_run0 :=
  box27686_21_gram1123_run0_eq

private def box27686_21_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1123_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram1123_left : Option (Grid 12) := box27686_21_gram1123_leftRows.map Grid.ofRows
private theorem box27686_21_gram1123_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1123_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram1123_left := by decide +kernel

private def box27686_21_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1123_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram1123_right : Option (Grid 12) := box27686_21_gram1123_rightRows.map Grid.ofRows
private theorem box27686_21_gram1123_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1123_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram1123_right := by decide +kernel

private def box27686_21_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1123_left.bind (run row27686Orientation.signs 32 0x7621768086b996b8967561756084849397838673617321738073975364539843763287a154716371537143714051954184a06370327043a7617560849174978391838173a07380737653645391436472607287a175a184a142a1a4715471a371637153714371a27170316370))).map Grid.toRows)
private def box27686_21_gram1124_run0 : Option (Grid 12) := box27686_21_gram1124_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1124_run0_eq : (box27686_21_gram1123_left.bind (run row27686Orientation.signs 32 0x7621768086b996b8967561756084849397838673617321738073975364539843763287a154716371537143714051954184a06370327043a7617560849174978391838173a07380737653645391436472607287a175a184a142a1a4715471a371637153714371a27170316370)) = box27686_21_gram1124_run0 := by decide +kernel

private def box27686_21_gram1124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1124_run0.bind (run row27686Orientation.signs 22 0x7621768086b996b8967561756084849397838673617321738073975364539843763287a15471637153714371))).map Grid.toRows)
private def box27686_21_gram1124_run32 : Option (Grid 12) := box27686_21_gram1124_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1124_run32_eq : (box27686_21_gram1124_run0.bind (run row27686Orientation.signs 22 0x7621768086b996b8967561756084849397838673617321738073975364539843763287a15471637153714371)) = box27686_21_gram1124_run32 := by decide +kernel

private theorem box27686_21_gram1124_run : box27686_21_gram1123_left.bind (run row27686Orientation.signs 54 0x7621768086b996b8967561756084849397838673617321738073975364539843763287a154716371537143714051954184a06370327043a7617560849174978391838173a07380737653645391436472607287a175a184a142a1a4715471a371637153714371a27170316370) = box27686_21_gram1124_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x7621768086b996b8967561756084849397838673617321738073975364539843763287a154716371537143714051954184a06370327043a7617560849174978391838173a07380737653645391436472607287a175a184a142a1a4715471a371637153714371a27170316370 box27686_21_gram1124_run0_eq (box27686_21_gram1124_run32_eq)

def box27686_21_gram1124 : Tree 12 := .close 54 0x7621768086b996b8967561756084849397838673617321738073975364539843763287a154716371537143714051954184a06370327043a7617560849174978391838173a07380737653645391436472607287a175a184a142a1a4715471a371637153714371a27170316370
private theorem box27686_21_gram1124_checked : box27686_21_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1123_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1124_run (by decide +kernel)

private def box27686_21_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1123_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758671954176216370983096b86175978376325471637121a063703270864064a561a5a6756175a0738073a6537653645391439043a072607287a175a184a1a4715471a371637153714371a27170316370))).map Grid.toRows)
private def box27686_21_gram1125_run0 : Option (Grid 12) := box27686_21_gram1125_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1125_run0_eq : (box27686_21_gram1123_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758671954176216370983096b86175978376325471637121a063703270864064a561a5a6756175a0738073a6537653645391439043a072607287a175a184a1a4715471a371637153714371a27170316370)) = box27686_21_gram1125_run0 := by decide +kernel

private def box27686_21_gram1125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1125_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b696758671954176216370983096b861759783))).map Grid.toRows)
private def box27686_21_gram1125_run32 : Option (Grid 12) := box27686_21_gram1125_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1125_run32_eq : (box27686_21_gram1125_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b696758671954176216370983096b861759783)) = box27686_21_gram1125_run32 := by decide +kernel

private theorem box27686_21_gram1125_run : box27686_21_gram1123_right.bind (run row27686Orientation.signs 45 0x63b996b8b39898b696758671954176216370983096b86175978376325471637121a063703270864064a561a5a6756175a0738073a6537653645391439043a072607287a175a184a1a4715471a371637153714371a27170316370) = box27686_21_gram1125_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b696758671954176216370983096b86175978376325471637121a063703270864064a561a5a6756175a0738073a6537653645391439043a072607287a175a184a1a4715471a371637153714371a27170316370 box27686_21_gram1125_run0_eq (box27686_21_gram1125_run32_eq)

def box27686_21_gram1125 : Tree 12 := .close 45 0x63b996b8b39898b696758671954176216370983096b86175978376325471637121a063703270864064a561a5a6756175a0738073a6537653645391439043a072607287a175a184a1a4715471a371637153714371a27170316370
private theorem box27686_21_gram1125_checked : box27686_21_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1123_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1125_run (by decide +kernel)

def box27686_21_gram1123 : Tree 12 := .split 19 0x849098308173217380737653637287a140515031327084735073765363726072537170313270 1 7 (-30666260814936) box27686_21_gram1124 box27686_21_gram1125
private theorem box27686_21_gram1123_checked : box27686_21_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1122_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1123_run box27686_21_gram1123_left_eq box27686_21_gram1123_right_eq box27686_21_gram1124_checked box27686_21_gram1125_checked

private def box27686_21_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1122_right.bind (run row27686Orientation.signs 32 0x97839183817376536370b193918376538490b1806370b740b398b09821738073765364726372b06287a1a08140519831503132709830b0a8a98342738173807350737653914363726072a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1126_run0 : Option (Grid 12) := box27686_21_gram1126_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1126_run0_eq : (box27686_21_gram1122_right.bind (run row27686Orientation.signs 32 0x97839183817376536370b193918376538490b1806370b740b398b09821738073765364726372b06287a1a08140519831503132709830b0a8a98342738173807350737653914363726072a3715371437170313270)) = box27686_21_gram1126_run0 := by decide +kernel

private def box27686_21_gram1126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1126_run0.bind (run row27686Orientation.signs 10 0x97839183817376536370b193918376538490b180))).map Grid.toRows)
private def box27686_21_gram1126_run32 : Option (Grid 12) := box27686_21_gram1126_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1126_run32_eq : (box27686_21_gram1126_run0.bind (run row27686Orientation.signs 10 0x97839183817376536370b193918376538490b180)) = box27686_21_gram1126_run32 := by decide +kernel

private theorem box27686_21_gram1126_run : box27686_21_gram1122_right.bind (run row27686Orientation.signs 42 0x97839183817376536370b193918376538490b1806370b740b398b09821738073765364726372b06287a1a08140519831503132709830b0a8a98342738173807350737653914363726072a3715371437170313270) = box27686_21_gram1126_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x97839183817376536370b193918376538490b1806370b740b398b09821738073765364726372b06287a1a08140519831503132709830b0a8a98342738173807350737653914363726072a3715371437170313270 box27686_21_gram1126_run0_eq (box27686_21_gram1126_run32_eq)

private def box27686_21_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1126_run32 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram1126_left : Option (Grid 12) := box27686_21_gram1126_leftRows.map Grid.ofRows
private theorem box27686_21_gram1126_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1126_run32 0 0 1 7 (-30666260814936) false = box27686_21_gram1126_left := by decide +kernel

private def box27686_21_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1126_run32 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram1126_right : Option (Grid 12) := box27686_21_gram1126_rightRows.map Grid.ofRows
private theorem box27686_21_gram1126_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1126_run32 0 0 1 7 (-30666260814936) true = box27686_21_gram1126_right := by decide +kernel

private def box27686_21_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1126_left.bind (run row27686Orientation.signs 32 0x861086b996b861b8b197b17696756175608484939783867381739843b792763287a1b78140818471637143719541973184a092a0b18063703270b09843a7b19761756084a974a983978391838173a0738073765364536472b072607287a175a184a142a1b781a4715471a371637153714371a2713271973170316370))).map Grid.toRows)
private def box27686_21_gram1127_run0 : Option (Grid 12) := box27686_21_gram1127_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1127_run0_eq : (box27686_21_gram1126_left.bind (run row27686Orientation.signs 32 0x861086b996b861b8b197b17696756175608484939783867381739843b792763287a1b78140818471637143719541973184a092a0b18063703270b09843a7b19761756084a974a983978391838173a0738073765364536472b072607287a175a184a142a1b781a4715471a371637153714371a2713271973170316370)) = box27686_21_gram1127_run0 := by decide +kernel

private def box27686_21_gram1127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1127_run0.bind (run row27686Orientation.signs 30 0x861086b996b861b8b197b17696756175608484939783867381739843b792763287a1b78140818471637143719541973184a092a0b18063703270b098))).map Grid.toRows)
private def box27686_21_gram1127_run32 : Option (Grid 12) := box27686_21_gram1127_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1127_run32_eq : (box27686_21_gram1127_run0.bind (run row27686Orientation.signs 30 0x861086b996b861b8b197b17696756175608484939783867381739843b792763287a1b78140818471637143719541973184a092a0b18063703270b098)) = box27686_21_gram1127_run32 := by decide +kernel

private theorem box27686_21_gram1127_run : box27686_21_gram1126_left.bind (run row27686Orientation.signs 62 0x861086b996b861b8b197b17696756175608484939783867381739843b792763287a1b78140818471637143719541973184a092a0b18063703270b09843a7b19761756084a974a983978391838173a0738073765364536472b072607287a175a184a142a1b781a4715471a371637153714371a2713271973170316370) = box27686_21_gram1127_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x861086b996b861b8b197b17696756175608484939783867381739843b792763287a1b78140818471637143719541973184a092a0b18063703270b09843a7b19761756084a974a983978391838173a0738073765364536472b072607287a175a184a142a1b781a4715471a371637153714371a2713271973170316370 box27686_21_gram1127_run0_eq (box27686_21_gram1127_run32_eq)

def box27686_21_gram1127 : Tree 12 := .close 62 0x861086b996b861b8b197b17696756175608484939783867381739843b792763287a1b78140818471637143719541973184a092a0b18063703270b09843a7b19761756084a974a983978391838173a0738073765364536472b072607287a175a184a142a1b781a4715471a371637153714371a2713271973170316370
private theorem box27686_21_gram1127_checked : box27686_21_gram1127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1126_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1127_run (by decide +kernel)

private def box27686_21_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1126_right.bind (run row27686Orientation.signs 32 0x70626081768086b996b861b8b197b17661756073b7929672763263719831973192a0637032708640b1976175a983a07380737653645391439043a072607287a175a184a1b781a971a4715471a371637153714371a2714071973170316370))).map Grid.toRows)
private def box27686_21_gram1128_run0 : Option (Grid 12) := box27686_21_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1128_run0_eq : (box27686_21_gram1126_right.bind (run row27686Orientation.signs 32 0x70626081768086b996b861b8b197b17661756073b7929672763263719831973192a0637032708640b1976175a983a07380737653645391439043a072607287a175a184a1b781a971a4715471a371637153714371a2714071973170316370)) = box27686_21_gram1128_run0 := by decide +kernel

private def box27686_21_gram1128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1128_run0.bind (run row27686Orientation.signs 15 0x70626081768086b996b861b8b197b17661756073b7929672763263719831))).map Grid.toRows)
private def box27686_21_gram1128_run32 : Option (Grid 12) := box27686_21_gram1128_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1128_run32_eq : (box27686_21_gram1128_run0.bind (run row27686Orientation.signs 15 0x70626081768086b996b861b8b197b17661756073b7929672763263719831)) = box27686_21_gram1128_run32 := by decide +kernel

private theorem box27686_21_gram1128_run : box27686_21_gram1126_right.bind (run row27686Orientation.signs 47 0x70626081768086b996b861b8b197b17661756073b7929672763263719831973192a0637032708640b1976175a983a07380737653645391439043a072607287a175a184a1b781a971a4715471a371637153714371a2714071973170316370) = box27686_21_gram1128_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x70626081768086b996b861b8b197b17661756073b7929672763263719831973192a0637032708640b1976175a983a07380737653645391439043a072607287a175a184a1b781a971a4715471a371637153714371a2714071973170316370 box27686_21_gram1128_run0_eq (box27686_21_gram1128_run32_eq)

def box27686_21_gram1128 : Tree 12 := .close 47 0x70626081768086b996b861b8b197b17661756073b7929672763263719831973192a0637032708640b1976175a983a07380737653645391439043a072607287a175a184a1b781a971a4715471a371637153714371a2714071973170316370
private theorem box27686_21_gram1128_checked : box27686_21_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1126_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1128_run (by decide +kernel)

def box27686_21_gram1126 : Tree 12 := .split 42 0x97839183817376536370b193918376538490b1806370b740b398b09821738073765364726372b06287a1a08140519831503132709830b0a8a98342738173807350737653914363726072a3715371437170313270 1 7 (-30666260814936) box27686_21_gram1127 box27686_21_gram1128
private theorem box27686_21_gram1126_checked : box27686_21_gram1126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1122_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1126_run box27686_21_gram1126_left_eq box27686_21_gram1126_right_eq box27686_21_gram1127_checked box27686_21_gram1128_checked

def box27686_21_gram1122 : Tree 12 := .split 11 0x7653637276536372a08154718173a073807387a175a1 3 7 (106995350528191) box27686_21_gram1123 box27686_21_gram1126
private theorem box27686_21_gram1122_checked : box27686_21_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1121_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1122_run box27686_21_gram1122_left_eq box27686_21_gram1122_right_eq box27686_21_gram1123_checked box27686_21_gram1126_checked

private def box27686_21_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1121_right.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
private def box27686_21_gram1129_run0 : Option (Grid 12) := box27686_21_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1129_run0_eq : (box27686_21_gram1121_right.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_21_gram1129_run0 := by decide +kernel

private theorem box27686_21_gram1129_run : box27686_21_gram1121_right.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_21_gram1129_run0 :=
  box27686_21_gram1129_run0_eq

private def box27686_21_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1129_run0 0 0 3 7 (106995350528191) false).map Grid.toRows)
private def box27686_21_gram1129_left : Option (Grid 12) := box27686_21_gram1129_leftRows.map Grid.ofRows
private theorem box27686_21_gram1129_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1129_run0 0 0 3 7 (106995350528191) false = box27686_21_gram1129_left := by decide +kernel

private def box27686_21_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1129_run0 0 0 3 7 (106995350528191) true).map Grid.toRows)
private def box27686_21_gram1129_right : Option (Grid 12) := box27686_21_gram1129_rightRows.map Grid.ofRows
private theorem box27686_21_gram1129_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1129_run0 0 0 3 7 (106995350528191) true = box27686_21_gram1129_right := by decide +kernel

private def box27686_21_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1129_left.bind (run row27686Orientation.signs 16 0x84a08490983081732173807387a1405150313270a0735073a072a37153717031))).map Grid.toRows)
private def box27686_21_gram1130_run0 : Option (Grid 12) := box27686_21_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1130_run0_eq : (box27686_21_gram1129_left.bind (run row27686Orientation.signs 16 0x84a08490983081732173807387a1405150313270a0735073a072a37153717031)) = box27686_21_gram1130_run0 := by decide +kernel

private theorem box27686_21_gram1130_run : box27686_21_gram1129_left.bind (run row27686Orientation.signs 16 0x84a08490983081732173807387a1405150313270a0735073a072a37153717031) = box27686_21_gram1130_run0 :=
  box27686_21_gram1130_run0_eq

private def box27686_21_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1130_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram1130_left : Option (Grid 12) := box27686_21_gram1130_leftRows.map Grid.ofRows
private theorem box27686_21_gram1130_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1130_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram1130_left := by decide +kernel

private def box27686_21_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1130_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram1130_right : Option (Grid 12) := box27686_21_gram1130_rightRows.map Grid.ofRows
private theorem box27686_21_gram1130_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1130_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram1130_right := by decide +kernel

private def box27686_21_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1130_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759843857195418541762184a096b861a521739753a65398439143635287a15471537143714051954184a0637032708640632043a7978352738173a0738073507376536453914364726372a072607287a175a184a142a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_21_gram1131_run0 : Option (Grid 12) := box27686_21_gram1131_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1131_run0_eq : (box27686_21_gram1130_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759843857195418541762184a096b861a521739753a65398439143635287a15471537143714051954184a0637032708640632043a7978352738173a0738073507376536453914364726372a072607287a175a184a142a1a4715471a371637153714371a2717031)) = box27686_21_gram1131_run0 := by decide +kernel

private def box27686_21_gram1131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1131_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b69675867563759843857195418541762184a096b861a521739753a65398439143635287a15471537143714051))).map Grid.toRows)
private def box27686_21_gram1131_run32 : Option (Grid 12) := box27686_21_gram1131_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1131_run32_eq : (box27686_21_gram1131_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b69675867563759843857195418541762184a096b861a521739753a65398439143635287a15471537143714051)) = box27686_21_gram1131_run32 := by decide +kernel

private theorem box27686_21_gram1131_run : box27686_21_gram1130_left.bind (run row27686Orientation.signs 58 0x63b996b8b39898b69675867563759843857195418541762184a096b861a521739753a65398439143635287a15471537143714051954184a0637032708640632043a7978352738173a0738073507376536453914364726372a072607287a175a184a142a1a4715471a371637153714371a2717031) = box27686_21_gram1131_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b996b8b39898b69675867563759843857195418541762184a096b861a521739753a65398439143635287a15471537143714051954184a0637032708640632043a7978352738173a0738073507376536453914364726372a072607287a175a184a142a1a4715471a371637153714371a2717031 box27686_21_gram1131_run0_eq (box27686_21_gram1131_run32_eq)

def box27686_21_gram1131 : Tree 12 := .close 58 0x63b996b8b39898b69675867563759843857195418541762184a096b861a521739753a65398439143635287a15471537143714051954184a0637032708640632043a7978352738173a0738073507376536453914364726372a072607287a175a184a142a1a4715471a371637153714371a2717031
private theorem box27686_21_gram1131_checked : box27686_21_gram1131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1130_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1131_run (by decide +kernel)

private def box27686_21_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1130_right.bind (run row27686Orientation.signs 32 0x826186b996b896758675617597838573827387a186719541762161a581732173a65376539143635287a154715371327098306320527381738073607287a175a1a371537143717031))).map Grid.toRows)
private def box27686_21_gram1132_run0 : Option (Grid 12) := box27686_21_gram1132_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1132_run0_eq : (box27686_21_gram1130_right.bind (run row27686Orientation.signs 32 0x826186b996b896758675617597838573827387a186719541762161a581732173a65376539143635287a154715371327098306320527381738073607287a175a1a371537143717031)) = box27686_21_gram1132_run0 := by decide +kernel

private def box27686_21_gram1132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1132_run0.bind (run row27686Orientation.signs 4 0x826186b996b89675))).map Grid.toRows)
private def box27686_21_gram1132_run32 : Option (Grid 12) := box27686_21_gram1132_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1132_run32_eq : (box27686_21_gram1132_run0.bind (run row27686Orientation.signs 4 0x826186b996b89675)) = box27686_21_gram1132_run32 := by decide +kernel

private theorem box27686_21_gram1132_run : box27686_21_gram1130_right.bind (run row27686Orientation.signs 36 0x826186b996b896758675617597838573827387a186719541762161a581732173a65376539143635287a154715371327098306320527381738073607287a175a1a371537143717031) = box27686_21_gram1132_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x826186b996b896758675617597838573827387a186719541762161a581732173a65376539143635287a154715371327098306320527381738073607287a175a1a371537143717031 box27686_21_gram1132_run0_eq (box27686_21_gram1132_run32_eq)

def box27686_21_gram1132 : Tree 12 := .close 36 0x826186b996b896758675617597838573827387a186719541762161a581732173a65376539143635287a154715371327098306320527381738073607287a175a1a371537143717031
private theorem box27686_21_gram1132_checked : box27686_21_gram1132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1130_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1132_run (by decide +kernel)

def box27686_21_gram1130 : Tree 12 := .split 16 0x84a08490983081732173807387a1405150313270a0735073a072a37153717031 1 7 (-30666260814936) box27686_21_gram1131 box27686_21_gram1132
private theorem box27686_21_gram1130_checked : box27686_21_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1129_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1130_run box27686_21_gram1130_left_eq box27686_21_gram1130_right_eq box27686_21_gram1131_checked box27686_21_gram1132_checked

private def box27686_21_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1129_right.bind (run row27686Orientation.signs 17 0x765384a084909830817321738073637287a1405150313270a0735073a37153717031))).map Grid.toRows)
private def box27686_21_gram1133_run0 : Option (Grid 12) := box27686_21_gram1133_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1133_run0_eq : (box27686_21_gram1129_right.bind (run row27686Orientation.signs 17 0x765384a084909830817321738073637287a1405150313270a0735073a37153717031)) = box27686_21_gram1133_run0 := by decide +kernel

private theorem box27686_21_gram1133_run : box27686_21_gram1129_right.bind (run row27686Orientation.signs 17 0x765384a084909830817321738073637287a1405150313270a0735073a37153717031) = box27686_21_gram1133_run0 :=
  box27686_21_gram1133_run0_eq

private def box27686_21_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1133_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram1133_left : Option (Grid 12) := box27686_21_gram1133_leftRows.map Grid.ofRows
private theorem box27686_21_gram1133_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1133_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram1133_left := by decide +kernel

private def box27686_21_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1133_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram1133_right : Option (Grid 12) := box27686_21_gram1133_rightRows.map Grid.ofRows
private theorem box27686_21_gram1133_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1133_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram1133_right := by decide +kernel

private def box27686_21_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1133_left.bind (run row27686Orientation.signs 32 0x98b696758675978397539843857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a27152714051973184a092a021a063703270a940864043a732a7a9838173a0738073507376536453914364726372a072607287a175a184a142a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_21_gram1134_run0 : Option (Grid 12) := box27686_21_gram1134_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1134_run0_eq : (box27686_21_gram1133_left.bind (run row27686Orientation.signs 32 0x98b696758675978397539843857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a27152714051973184a092a021a063703270a940864043a732a7a9838173a0738073507376536453914364726372a072607287a175a184a142a1a4715471a371637153714371a2717031)) = box27686_21_gram1134_run0 := by decide +kernel

private def box27686_21_gram1134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1134_run0.bind (run row27686Orientation.signs 32 0x98b696758675978397539843857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a27152714051973184a0))).map Grid.toRows)
private def box27686_21_gram1134_run32 : Option (Grid 12) := box27686_21_gram1134_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1134_run32_eq : (box27686_21_gram1134_run0.bind (run row27686Orientation.signs 32 0x98b696758675978397539843857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a27152714051973184a0)) = box27686_21_gram1134_run32 := by decide +kernel

private theorem box27686_21_gram1134_run : box27686_21_gram1133_left.bind (run row27686Orientation.signs 64 0x98b696758675978397539843857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a27152714051973184a092a021a063703270a940864043a732a7a9838173a0738073507376536453914364726372a072607287a175a184a142a1a4715471a371637153714371a2717031) = box27686_21_gram1134_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x98b696758675978397539843857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a27152714051973184a092a021a063703270a940864043a732a7a9838173a0738073507376536453914364726372a072607287a175a184a142a1a4715471a371637153714371a2717031 box27686_21_gram1134_run0_eq (box27686_21_gram1134_run32_eq)

def box27686_21_gram1134 : Tree 12 := .close 64 0x98b696758675978397539843857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a27152714051973184a092a021a063703270a940864043a732a7a9838173a0738073507376536453914364726372a072607287a175a184a142a1a4715471a371637153714371a2717031
private theorem box27686_21_gram1134_checked : box27686_21_gram1134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1133_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1134_run (by decide +kernel)

private def box27686_21_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1133_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617576218640983021a761a521738073a6536453904376926472635287a152a19571857163715371a27192a021a0439063703270632032a7a983978352738173a07391439043a072607287a175a1a37153714371a2717031))).map Grid.toRows)
private def box27686_21_gram1135_run0 : Option (Grid 12) := box27686_21_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1135_run0_eq : (box27686_21_gram1133_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617576218640983021a761a521738073a6536453904376926472635287a152a19571857163715371a27192a021a0439063703270632032a7a983978352738173a07391439043a072607287a175a1a37153714371a2717031)) = box27686_21_gram1135_run0 := by decide +kernel

private def box27686_21_gram1135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1135_run0.bind (run row27686Orientation.signs 19 0x70627681608186b996b896758675617576218640983021a761a521738073a653645390437692))).map Grid.toRows)
private def box27686_21_gram1135_run32 : Option (Grid 12) := box27686_21_gram1135_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1135_run32_eq : (box27686_21_gram1135_run0.bind (run row27686Orientation.signs 19 0x70627681608186b996b896758675617576218640983021a761a521738073a653645390437692)) = box27686_21_gram1135_run32 := by decide +kernel

private theorem box27686_21_gram1135_run : box27686_21_gram1133_right.bind (run row27686Orientation.signs 51 0x70627681608186b996b896758675617576218640983021a761a521738073a6536453904376926472635287a152a19571857163715371a27192a021a0439063703270632032a7a983978352738173a07391439043a072607287a175a1a37153714371a2717031) = box27686_21_gram1135_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x70627681608186b996b896758675617576218640983021a761a521738073a6536453904376926472635287a152a19571857163715371a27192a021a0439063703270632032a7a983978352738173a07391439043a072607287a175a1a37153714371a2717031 box27686_21_gram1135_run0_eq (box27686_21_gram1135_run32_eq)

def box27686_21_gram1135 : Tree 12 := .close 51 0x70627681608186b996b896758675617576218640983021a761a521738073a6536453904376926472635287a152a19571857163715371a27192a021a0439063703270632032a7a983978352738173a07391439043a072607287a175a1a37153714371a2717031
private theorem box27686_21_gram1135_checked : box27686_21_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1133_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1135_run (by decide +kernel)

def box27686_21_gram1133 : Tree 12 := .split 17 0x765384a084909830817321738073637287a1405150313270a0735073a37153717031 1 7 (-30666260814936) box27686_21_gram1134 box27686_21_gram1135
private theorem box27686_21_gram1133_checked : box27686_21_gram1133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1129_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1133_run box27686_21_gram1133_left_eq box27686_21_gram1133_right_eq box27686_21_gram1134_checked box27686_21_gram1135_checked

def box27686_21_gram1129 : Tree 12 := .split 2 0x547175a1 3 7 (106995350528191) box27686_21_gram1130 box27686_21_gram1133
private theorem box27686_21_gram1129_checked : box27686_21_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1121_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1129_run box27686_21_gram1129_left_eq box27686_21_gram1129_right_eq box27686_21_gram1130_checked box27686_21_gram1133_checked

def box27686_21_gram1121 : Tree 12 := .split 1 0x7031 1 10 (82107188418114) box27686_21_gram1122 box27686_21_gram1129
theorem box27686_21_gram1121_checked : box27686_21_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1115_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1121_run box27686_21_gram1121_left_eq box27686_21_gram1121_right_eq box27686_21_gram1122_checked box27686_21_gram1129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

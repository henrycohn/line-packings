module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1309_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_23_gram1315_run0 : Option (Grid 12) := box27686_23_gram1315_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1315_run0_eq : (box27686_23_gram1309_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_23_gram1315_run0 := by decide +kernel

private theorem box27686_23_gram1315_run : box27686_23_gram1309_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_23_gram1315_run0 :=
  box27686_23_gram1315_run0_eq

private def box27686_23_gram1315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1315_run0 0 0 1 10 (82972851789725) false).map Grid.toRows)
private def box27686_23_gram1315_left : Option (Grid 12) := box27686_23_gram1315_leftRows.map Grid.ofRows
private theorem box27686_23_gram1315_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1315_run0 0 0 1 10 (82972851789725) false = box27686_23_gram1315_left := by decide +kernel

private def box27686_23_gram1315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1315_run0 0 0 1 10 (82972851789725) true).map Grid.toRows)
private def box27686_23_gram1315_right : Option (Grid 12) := box27686_23_gram1315_rightRows.map Grid.ofRows
private theorem box27686_23_gram1315_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1315_run0 0 0 1 10 (82972851789725) true = box27686_23_gram1315_right := by decide +kernel

private def box27686_23_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1315_left.bind (run row27686Orientation.signs 14 0x7653637287a1a0819830765363728173a073807387a175a154a1a471))).map Grid.toRows)
private def box27686_23_gram1316_run0 : Option (Grid 12) := box27686_23_gram1316_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1316_run0_eq : (box27686_23_gram1315_left.bind (run row27686Orientation.signs 14 0x7653637287a1a0819830765363728173a073807387a175a154a1a471)) = box27686_23_gram1316_run0 := by decide +kernel

private theorem box27686_23_gram1316_run : box27686_23_gram1315_left.bind (run row27686Orientation.signs 14 0x7653637287a1a0819830765363728173a073807387a175a154a1a471) = box27686_23_gram1316_run0 :=
  box27686_23_gram1316_run0_eq

private def box27686_23_gram1316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1316_run0 0 0 3 7 (107613615115600) false).map Grid.toRows)
private def box27686_23_gram1316_left : Option (Grid 12) := box27686_23_gram1316_leftRows.map Grid.ofRows
private theorem box27686_23_gram1316_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1316_run0 0 0 3 7 (107613615115600) false = box27686_23_gram1316_left := by decide +kernel

private def box27686_23_gram1316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1316_run0 0 0 3 7 (107613615115600) true).map Grid.toRows)
private def box27686_23_gram1316_right : Option (Grid 12) := box27686_23_gram1316_rightRows.map Grid.ofRows
private theorem box27686_23_gram1316_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1316_run0 0 0 3 7 (107613615115600) true = box27686_23_gram1316_right := by decide +kernel

private def box27686_23_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1316_left.bind (run row27686Orientation.signs 12 0x849098308073765363723270765363726072537170313270))).map Grid.toRows)
private def box27686_23_gram1317_run0 : Option (Grid 12) := box27686_23_gram1317_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1317_run0_eq : (box27686_23_gram1316_left.bind (run row27686Orientation.signs 12 0x849098308073765363723270765363726072537170313270)) = box27686_23_gram1317_run0 := by decide +kernel

private theorem box27686_23_gram1317_run : box27686_23_gram1316_left.bind (run row27686Orientation.signs 12 0x849098308073765363723270765363726072537170313270) = box27686_23_gram1317_run0 :=
  box27686_23_gram1317_run0_eq

private def box27686_23_gram1317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1317_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1317_left : Option (Grid 12) := box27686_23_gram1317_leftRows.map Grid.ofRows
private theorem box27686_23_gram1317_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1317_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1317_left := by decide +kernel

private def box27686_23_gram1317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1317_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1317_right : Option (Grid 12) := box27686_23_gram1317_rightRows.map Grid.ofRows
private theorem box27686_23_gram1317_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1317_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1317_right := by decide +kernel

private def box27686_23_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1317_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984386719541762184a096b86175867361732173914376325471637153714371405163703270983043a76175a07380735073765387a175a1a4715471a37170316370))).map Grid.toRows)
private def box27686_23_gram1318_run0 : Option (Grid 12) := box27686_23_gram1318_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1318_run0_eq : (box27686_23_gram1317_left.bind (run row27686Orientation.signs 32 0x98b6967597839753984386719541762184a096b86175867361732173914376325471637153714371405163703270983043a76175a07380735073765387a175a1a4715471a37170316370)) = box27686_23_gram1318_run0 := by decide +kernel

private def box27686_23_gram1318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1318_run0.bind (run row27686Orientation.signs 5 0x98b69675978397539843))).map Grid.toRows)
private def box27686_23_gram1318_run32 : Option (Grid 12) := box27686_23_gram1318_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1318_run32_eq : (box27686_23_gram1318_run0.bind (run row27686Orientation.signs 5 0x98b69675978397539843)) = box27686_23_gram1318_run32 := by decide +kernel

private theorem box27686_23_gram1318_run : box27686_23_gram1317_left.bind (run row27686Orientation.signs 37 0x98b6967597839753984386719541762184a096b86175867361732173914376325471637153714371405163703270983043a76175a07380735073765387a175a1a4715471a37170316370) = box27686_23_gram1318_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b6967597839753984386719541762184a096b86175867361732173914376325471637153714371405163703270983043a76175a07380735073765387a175a1a4715471a37170316370 box27686_23_gram1318_run0_eq (box27686_23_gram1318_run32_eq)

def box27686_23_gram1318 : Tree 12 := .close 37 0x98b6967597839753984386719541762184a096b86175867361732173914376325471637153714371405163703270983043a76175a07380735073765387a175a1a4715471a37170316370
private theorem box27686_23_gram1318_checked : box27686_23_gram1318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1317_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1318_run (by decide +kernel)

private def box27686_23_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1317_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386719541762196b8617561732173763254716371637032708640983064a5a67561758073a653765364539143607287a175a15471a371637153714371407170316370))).map Grid.toRows)
private def box27686_23_gram1319_run0 : Option (Grid 12) := box27686_23_gram1319_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1319_run0_eq : (box27686_23_gram1317_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386719541762196b8617561732173763254716371637032708640983064a5a67561758073a653765364539143607287a175a15471a371637153714371407170316370)) = box27686_23_gram1319_run0 := by decide +kernel

private def box27686_23_gram1319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1319_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967597838671))).map Grid.toRows)
private def box27686_23_gram1319_run32 : Option (Grid 12) := box27686_23_gram1319_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1319_run32_eq : (box27686_23_gram1319_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967597838671)) = box27686_23_gram1319_run32 := by decide +kernel

private theorem box27686_23_gram1319_run : box27686_23_gram1317_right.bind (run row27686Orientation.signs 38 0x86b996b898b69675978386719541762196b8617561732173763254716371637032708640983064a5a67561758073a653765364539143607287a175a15471a371637153714371407170316370) = box27686_23_gram1319_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b69675978386719541762196b8617561732173763254716371637032708640983064a5a67561758073a653765364539143607287a175a15471a371637153714371407170316370 box27686_23_gram1319_run0_eq (box27686_23_gram1319_run32_eq)

def box27686_23_gram1319 : Tree 12 := .close 38 0x86b996b898b69675978386719541762196b8617561732173763254716371637032708640983064a5a67561758073a653765364539143607287a175a15471a371637153714371407170316370
private theorem box27686_23_gram1319_checked : box27686_23_gram1319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1317_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1319_run (by decide +kernel)

def box27686_23_gram1317 : Tree 12 := .split 12 0x849098308073765363723270765363726072537170313270 1 7 (-31734926331189) box27686_23_gram1318 box27686_23_gram1319
private theorem box27686_23_gram1317_checked : box27686_23_gram1317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1316_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1317_run box27686_23_gram1317_left_eq box27686_23_gram1317_right_eq box27686_23_gram1318_checked box27686_23_gram1319_checked

private def box27686_23_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1316_right.bind (run row27686Orientation.signs 32 0x7653a08192a021a0a971a271983190318490b1806370b740b098b19397839183817321738073765364726372b06287a14051983150313270b0a8a983918342738173a073807350737653914363726072a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1320_run0 : Option (Grid 12) := box27686_23_gram1320_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1320_run0_eq : (box27686_23_gram1316_right.bind (run row27686Orientation.signs 32 0x7653a08192a021a0a971a271983190318490b1806370b740b098b19397839183817321738073765364726372b06287a14051983150313270b0a8a983918342738173a073807350737653914363726072a3715371437170313270)) = box27686_23_gram1320_run0 := by decide +kernel

private def box27686_23_gram1320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1320_run0.bind (run row27686Orientation.signs 13 0x7653a08192a021a0a971a271983190318490b1806370b740b098))).map Grid.toRows)
private def box27686_23_gram1320_run32 : Option (Grid 12) := box27686_23_gram1320_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1320_run32_eq : (box27686_23_gram1320_run0.bind (run row27686Orientation.signs 13 0x7653a08192a021a0a971a271983190318490b1806370b740b098)) = box27686_23_gram1320_run32 := by decide +kernel

private theorem box27686_23_gram1320_run : box27686_23_gram1316_right.bind (run row27686Orientation.signs 45 0x7653a08192a021a0a971a271983190318490b1806370b740b098b19397839183817321738073765364726372b06287a14051983150313270b0a8a983918342738173a073807350737653914363726072a3715371437170313270) = box27686_23_gram1320_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x7653a08192a021a0a971a271983190318490b1806370b740b098b19397839183817321738073765364726372b06287a14051983150313270b0a8a983918342738173a073807350737653914363726072a3715371437170313270 box27686_23_gram1320_run0_eq (box27686_23_gram1320_run32_eq)

private def box27686_23_gram1320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1320_run32 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1320_left : Option (Grid 12) := box27686_23_gram1320_leftRows.map Grid.ofRows
private theorem box27686_23_gram1320_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1320_run32 0 0 1 7 (-31734926331189) false = box27686_23_gram1320_left := by decide +kernel

private def box27686_23_gram1320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1320_run32 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1320_right : Option (Grid 12) := box27686_23_gram1320_rightRows.map Grid.ofRows
private theorem box27686_23_gram1320_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1320_run32 0 0 1 7 (-31734926331189) true = box27686_23_gram1320_right := by decide +kernel

private def box27686_23_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1320_left.bind (run row27686Orientation.signs 32 0x762121a0768086b996b861b860b8b098b197b17661759783867381736173807398439043b7929672b062763287a184a1b781b281a08163714371a2718271973192a082a021a0b18063703270b09843a7b297b19761756084a974a983978391838173a0738073765364536472b072607287a175a184a142a1b781a4715471a371637153714371a2713271973170316370))).map Grid.toRows)
private def box27686_23_gram1321_run0 : Option (Grid 12) := box27686_23_gram1321_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1321_run0_eq : (box27686_23_gram1320_left.bind (run row27686Orientation.signs 32 0x762121a0768086b996b861b860b8b098b197b17661759783867381736173807398439043b7929672b062763287a184a1b781b281a08163714371a2718271973192a082a021a0b18063703270b09843a7b297b19761756084a974a983978391838173a0738073765364536472b072607287a175a184a142a1b781a4715471a371637153714371a2713271973170316370)) = box27686_23_gram1321_run0 := by decide +kernel

private def box27686_23_gram1321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1321_run0.bind (run row27686Orientation.signs 32 0x762121a0768086b996b861b860b8b098b197b17661759783867381736173807398439043b7929672b062763287a184a1b781b281a08163714371a2718271973192a082a021a0b18063703270b09843a7))).map Grid.toRows)
private def box27686_23_gram1321_run32 : Option (Grid 12) := box27686_23_gram1321_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1321_run32_eq : (box27686_23_gram1321_run0.bind (run row27686Orientation.signs 32 0x762121a0768086b996b861b860b8b098b197b17661759783867381736173807398439043b7929672b062763287a184a1b781b281a08163714371a2718271973192a082a021a0b18063703270b09843a7)) = box27686_23_gram1321_run32 := by decide +kernel

private def box27686_23_gram1321_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1321_run32.bind (run row27686Orientation.signs 8 0x762121a0768086b996b861b860b8b098))).map Grid.toRows)
private def box27686_23_gram1321_run64 : Option (Grid 12) := box27686_23_gram1321_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1321_run64_eq : (box27686_23_gram1321_run32.bind (run row27686Orientation.signs 8 0x762121a0768086b996b861b860b8b098)) = box27686_23_gram1321_run64 := by decide +kernel

private theorem box27686_23_gram1321_run : box27686_23_gram1320_left.bind (run row27686Orientation.signs 72 0x762121a0768086b996b861b860b8b098b197b17661759783867381736173807398439043b7929672b062763287a184a1b781b281a08163714371a2718271973192a082a021a0b18063703270b09843a7b297b19761756084a974a983978391838173a0738073765364536472b072607287a175a184a142a1b781a4715471a371637153714371a2713271973170316370) = box27686_23_gram1321_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x762121a0768086b996b861b860b8b098b197b17661759783867381736173807398439043b7929672b062763287a184a1b781b281a08163714371a2718271973192a082a021a0b18063703270b09843a7b297b19761756084a974a983978391838173a0738073765364536472b072607287a175a184a142a1b781a4715471a371637153714371a2713271973170316370 box27686_23_gram1321_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x762121a0768086b996b861b860b8b098b197b17661759783867381736173807398439043b7929672b062763287a184a1b781b281a08163714371a2718271973192a082a021a0b18063703270b09843a7 box27686_23_gram1321_run32_eq (box27686_23_gram1321_run64_eq))

def box27686_23_gram1321 : Tree 12 := .close 72 0x762121a0768086b996b861b860b8b098b197b17661759783867381736173807398439043b7929672b062763287a184a1b781b281a08163714371a2718271973192a082a021a0b18063703270b09843a7b297b19761756084a974a983978391838173a0738073765364536472b072607287a175a184a142a1b781a4715471a371637153714371a2713271973170316370
private theorem box27686_23_gram1321_checked : box27686_23_gram1321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1320_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1321_run (by decide +kernel)

private def box27686_23_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1320_right.bind (run row27686Orientation.signs 32 0x21b6b2862186617582738671b271762186b996b861b8b197b1766175b7929672763287a1b78163719831973192a082a0b1a021a06370327086406120b098b297b1976175a98397838173a07380737653645391439043a072607287a175a184a1b781a971a4715471a371637153714371a27170316370))).map Grid.toRows)
private def box27686_23_gram1322_run0 : Option (Grid 12) := box27686_23_gram1322_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1322_run0_eq : (box27686_23_gram1320_right.bind (run row27686Orientation.signs 32 0x21b6b2862186617582738671b271762186b996b861b8b197b1766175b7929672763287a1b78163719831973192a082a0b1a021a06370327086406120b098b297b1976175a98397838173a07380737653645391439043a072607287a175a184a1b781a971a4715471a371637153714371a27170316370)) = box27686_23_gram1322_run0 := by decide +kernel

private def box27686_23_gram1322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1322_run0.bind (run row27686Orientation.signs 27 0x21b6b2862186617582738671b271762186b996b861b8b197b1766175b7929672763287a1b78163719831973192a082a0b1a021a06370))).map Grid.toRows)
private def box27686_23_gram1322_run32 : Option (Grid 12) := box27686_23_gram1322_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1322_run32_eq : (box27686_23_gram1322_run0.bind (run row27686Orientation.signs 27 0x21b6b2862186617582738671b271762186b996b861b8b197b1766175b7929672763287a1b78163719831973192a082a0b1a021a06370)) = box27686_23_gram1322_run32 := by decide +kernel

private theorem box27686_23_gram1322_run : box27686_23_gram1320_right.bind (run row27686Orientation.signs 59 0x21b6b2862186617582738671b271762186b996b861b8b197b1766175b7929672763287a1b78163719831973192a082a0b1a021a06370327086406120b098b297b1976175a98397838173a07380737653645391439043a072607287a175a184a1b781a971a4715471a371637153714371a27170316370) = box27686_23_gram1322_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x21b6b2862186617582738671b271762186b996b861b8b197b1766175b7929672763287a1b78163719831973192a082a0b1a021a06370327086406120b098b297b1976175a98397838173a07380737653645391439043a072607287a175a184a1b781a971a4715471a371637153714371a27170316370 box27686_23_gram1322_run0_eq (box27686_23_gram1322_run32_eq)

def box27686_23_gram1322 : Tree 12 := .close 59 0x21b6b2862186617582738671b271762186b996b861b8b197b1766175b7929672763287a1b78163719831973192a082a0b1a021a06370327086406120b098b297b1976175a98397838173a07380737653645391439043a072607287a175a184a1b781a971a4715471a371637153714371a27170316370
private theorem box27686_23_gram1322_checked : box27686_23_gram1322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1320_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1322_run (by decide +kernel)

def box27686_23_gram1320 : Tree 12 := .split 45 0x7653a08192a021a0a971a271983190318490b1806370b740b098b19397839183817321738073765364726372b06287a14051983150313270b0a8a983918342738173a073807350737653914363726072a3715371437170313270 1 7 (-31734926331189) box27686_23_gram1321 box27686_23_gram1322
private theorem box27686_23_gram1320_checked : box27686_23_gram1320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1316_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1320_run box27686_23_gram1320_left_eq box27686_23_gram1320_right_eq box27686_23_gram1321_checked box27686_23_gram1322_checked

def box27686_23_gram1316 : Tree 12 := .split 14 0x7653637287a1a0819830765363728173a073807387a175a154a1a471 3 7 (107613615115600) box27686_23_gram1317 box27686_23_gram1320
private theorem box27686_23_gram1316_checked : box27686_23_gram1316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1315_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1316_run box27686_23_gram1316_left_eq box27686_23_gram1316_right_eq box27686_23_gram1317_checked box27686_23_gram1320_checked

private def box27686_23_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1315_right.bind (run row27686Orientation.signs 2 0x547175a1))).map Grid.toRows)
private def box27686_23_gram1323_run0 : Option (Grid 12) := box27686_23_gram1323_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1323_run0_eq : (box27686_23_gram1315_right.bind (run row27686Orientation.signs 2 0x547175a1)) = box27686_23_gram1323_run0 := by decide +kernel

private theorem box27686_23_gram1323_run : box27686_23_gram1315_right.bind (run row27686Orientation.signs 2 0x547175a1) = box27686_23_gram1323_run0 :=
  box27686_23_gram1323_run0_eq

private def box27686_23_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1323_run0 0 0 3 7 (107613615115600) false).map Grid.toRows)
private def box27686_23_gram1323_left : Option (Grid 12) := box27686_23_gram1323_leftRows.map Grid.ofRows
private theorem box27686_23_gram1323_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1323_run0 0 0 3 7 (107613615115600) false = box27686_23_gram1323_left := by decide +kernel

private def box27686_23_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1323_run0 0 0 3 7 (107613615115600) true).map Grid.toRows)
private def box27686_23_gram1323_right : Option (Grid 12) := box27686_23_gram1323_rightRows.map Grid.ofRows
private theorem box27686_23_gram1323_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1323_run0 0 0 3 7 (107613615115600) true = box27686_23_gram1323_right := by decide +kernel

private def box27686_23_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1323_left.bind (run row27686Orientation.signs 5 0x32706320607270313270))).map Grid.toRows)
private def box27686_23_gram1324_run0 : Option (Grid 12) := box27686_23_gram1324_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1324_run0_eq : (box27686_23_gram1323_left.bind (run row27686Orientation.signs 5 0x32706320607270313270)) = box27686_23_gram1324_run0 := by decide +kernel

private theorem box27686_23_gram1324_run : box27686_23_gram1323_left.bind (run row27686Orientation.signs 5 0x32706320607270313270) = box27686_23_gram1324_run0 :=
  box27686_23_gram1324_run0_eq

private def box27686_23_gram1324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1324_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1324_left : Option (Grid 12) := box27686_23_gram1324_leftRows.map Grid.ofRows
private theorem box27686_23_gram1324_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1324_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1324_left := by decide +kernel

private def box27686_23_gram1324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1324_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1324_right : Option (Grid 12) := box27686_23_gram1324_rightRows.map Grid.ofRows
private theorem box27686_23_gram1324_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1324_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1324_right := by decide +kernel

private def box27686_23_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1324_left.bind (run row27686Orientation.signs 32 0x649096806480864086b996b896756084978398439043647195414031762184a0864061a58493217380739753a653765364536472635287a142a1547153714371a2714051954184a0849063703270983043a7527381732173a0738073507376539143a07287a175a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram1325_run0 : Option (Grid 12) := box27686_23_gram1325_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1325_run0_eq : (box27686_23_gram1324_left.bind (run row27686Orientation.signs 32 0x649096806480864086b996b896756084978398439043647195414031762184a0864061a58493217380739753a653765364536472635287a142a1547153714371a2714051954184a0849063703270983043a7527381732173a0738073507376539143a07287a175a1a4715471a3716371537143717031)) = box27686_23_gram1325_run0 := by decide +kernel

private def box27686_23_gram1325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1325_run0.bind (run row27686Orientation.signs 27 0x649096806480864086b996b896756084978398439043647195414031762184a0864061a58493217380739753a6537653645364726352))).map Grid.toRows)
private def box27686_23_gram1325_run32 : Option (Grid 12) := box27686_23_gram1325_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1325_run32_eq : (box27686_23_gram1325_run0.bind (run row27686Orientation.signs 27 0x649096806480864086b996b896756084978398439043647195414031762184a0864061a58493217380739753a6537653645364726352)) = box27686_23_gram1325_run32 := by decide +kernel

private theorem box27686_23_gram1325_run : box27686_23_gram1324_left.bind (run row27686Orientation.signs 59 0x649096806480864086b996b896756084978398439043647195414031762184a0864061a58493217380739753a653765364536472635287a142a1547153714371a2714051954184a0849063703270983043a7527381732173a0738073507376539143a07287a175a1a4715471a3716371537143717031) = box27686_23_gram1325_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x649096806480864086b996b896756084978398439043647195414031762184a0864061a58493217380739753a653765364536472635287a142a1547153714371a2714051954184a0849063703270983043a7527381732173a0738073507376539143a07287a175a1a4715471a3716371537143717031 box27686_23_gram1325_run0_eq (box27686_23_gram1325_run32_eq)

def box27686_23_gram1325 : Tree 12 := .close 59 0x649096806480864086b996b896756084978398439043647195414031762184a0864061a58493217380739753a653765364536472635287a142a1547153714371a2714051954184a0849063703270983043a7527381732173a0738073507376539143a07287a175a1a4715471a3716371537143717031
private theorem box27686_23_gram1325_checked : box27686_23_gram1325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1324_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1325_run (by decide +kernel)

private def box27686_23_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1324_right.bind (run row27686Orientation.signs 32 0x98b6967586717621983086b996b89675867561759783867385739541762161a521738073a653635253716370327098306320617587a352738073765391439043607287a175a15471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram1326_run0 : Option (Grid 12) := box27686_23_gram1326_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1326_run0_eq : (box27686_23_gram1324_right.bind (run row27686Orientation.signs 32 0x98b6967586717621983086b996b89675867561759783867385739541762161a521738073a653635253716370327098306320617587a352738073765391439043607287a175a15471a3716371537143717031)) = box27686_23_gram1326_run0 := by decide +kernel

private def box27686_23_gram1326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1326_run0.bind (run row27686Orientation.signs 9 0x98b6967586717621983086b996b896758675))).map Grid.toRows)
private def box27686_23_gram1326_run32 : Option (Grid 12) := box27686_23_gram1326_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1326_run32_eq : (box27686_23_gram1326_run0.bind (run row27686Orientation.signs 9 0x98b6967586717621983086b996b896758675)) = box27686_23_gram1326_run32 := by decide +kernel

private theorem box27686_23_gram1326_run : box27686_23_gram1324_right.bind (run row27686Orientation.signs 41 0x98b6967586717621983086b996b89675867561759783867385739541762161a521738073a653635253716370327098306320617587a352738073765391439043607287a175a15471a3716371537143717031) = box27686_23_gram1326_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b6967586717621983086b996b89675867561759783867385739541762161a521738073a653635253716370327098306320617587a352738073765391439043607287a175a15471a3716371537143717031 box27686_23_gram1326_run0_eq (box27686_23_gram1326_run32_eq)

def box27686_23_gram1326 : Tree 12 := .close 41 0x98b6967586717621983086b996b89675867561759783867385739541762161a521738073a653635253716370327098306320617587a352738073765391439043607287a175a15471a3716371537143717031
private theorem box27686_23_gram1326_checked : box27686_23_gram1326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1324_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1326_run (by decide +kernel)

def box27686_23_gram1324 : Tree 12 := .split 5 0x32706320607270313270 1 7 (-31734926331189) box27686_23_gram1325 box27686_23_gram1326
private theorem box27686_23_gram1324_checked : box27686_23_gram1324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1323_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1324_run box27686_23_gram1324_left_eq box27686_23_gram1324_right_eq box27686_23_gram1325_checked box27686_23_gram1326_checked

private def box27686_23_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1323_right.bind (run row27686Orientation.signs 24 0x7653637284a0849043909830817380737653637287a1217376534051503132706320a0735073a0726072a37153717031))).map Grid.toRows)
private def box27686_23_gram1327_run0 : Option (Grid 12) := box27686_23_gram1327_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1327_run0_eq : (box27686_23_gram1323_right.bind (run row27686Orientation.signs 24 0x7653637284a0849043909830817380737653637287a1217376534051503132706320a0735073a0726072a37153717031)) = box27686_23_gram1327_run0 := by decide +kernel

private theorem box27686_23_gram1327_run : box27686_23_gram1323_right.bind (run row27686Orientation.signs 24 0x7653637284a0849043909830817380737653637287a1217376534051503132706320a0735073a0726072a37153717031) = box27686_23_gram1327_run0 :=
  box27686_23_gram1327_run0_eq

private def box27686_23_gram1327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1327_run0 0 0 1 7 (-31734926331189) false).map Grid.toRows)
private def box27686_23_gram1327_left : Option (Grid 12) := box27686_23_gram1327_leftRows.map Grid.ofRows
private theorem box27686_23_gram1327_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1327_run0 0 0 1 7 (-31734926331189) false = box27686_23_gram1327_left := by decide +kernel

private def box27686_23_gram1327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1327_run0 0 0 1 7 (-31734926331189) true).map Grid.toRows)
private def box27686_23_gram1327_right : Option (Grid 12) := box27686_23_gram1327_rightRows.map Grid.ofRows
private theorem box27686_23_gram1327_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1327_run0 0 0 1 7 (-31734926331189) true = box27686_23_gram1327_right := by decide +kernel

private def box27686_23_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1327_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597839753984387a1857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a271527140519731503184a092a021a063703270a940864043a732a7a9838173a07380736453914364726372a072607287a175a184a142a1a4715471a371637153714371a27132717031))).map Grid.toRows)
private def box27686_23_gram1328_run0 : Option (Grid 12) := box27686_23_gram1328_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1328_run0_eq : (box27686_23_gram1327_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597839753984387a1857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a271527140519731503184a092a021a063703270a940864043a732a7a9838173a07380736453914364726372a072607287a175a184a142a1a4715471a371637153714371a27132717031)) = box27686_23_gram1328_run0 := by decide +kernel

private def box27686_23_gram1328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1328_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597839753984387a1857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a2715271405197315031))).map Grid.toRows)
private def box27686_23_gram1328_run32 : Option (Grid 12) := box27686_23_gram1328_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1328_run32_eq : (box27686_23_gram1328_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597839753984387a1857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a2715271405197315031)) = box27686_23_gram1328_run32 := by decide +kernel

private def box27686_23_gram1328_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1328_run32.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_23_gram1328_run64 : Option (Grid 12) := box27686_23_gram1328_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1328_run64_eq : (box27686_23_gram1328_run32.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_23_gram1328_run64 := by decide +kernel

private theorem box27686_23_gram1328_run : box27686_23_gram1327_left.bind (run row27686Orientation.signs 67 0x86b996b898b69675867597839753984387a1857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a271527140519731503184a092a021a063703270a940864043a732a7a9838173a07380736453914364726372a072607287a175a184a142a1a4715471a371637153714371a27132717031) = box27686_23_gram1328_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x86b996b898b69675867597839753984387a1857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a271527140519731503184a092a021a063703270a940864043a732a7a9838173a07380736453914364726372a072607287a175a184a142a1a4715471a371637153714371a27132717031 box27686_23_gram1328_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x86b996b898b69675867597839753984387a1857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a2715271405197315031 box27686_23_gram1328_run32_eq (box27686_23_gram1328_run64_eq))

def box27686_23_gram1328 : Tree 12 := .close 67 0x86b996b898b69675867597839753984387a1857195418541762184a021a086b996b861a581738073a653984391439672635287a152a1547153714371a271527140519731503184a092a021a063703270a940864043a732a7a9838173a07380736453914364726372a072607287a175a184a142a1a4715471a371637153714371a27132717031
private theorem box27686_23_gram1328_checked : box27686_23_gram1328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1327_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1328_run (by decide +kernel)

private def box27686_23_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1327_right.bind (run row27686Orientation.signs 32 0x98b696758671762196b8617576218640983061a521738073a6536453769296726472635287a152a195715471637153715271427140519731503184a092a021a06370327032a76175a98397838173a073807391439043a072607287a175a15471a37153714371a2717031))).map Grid.toRows)
private def box27686_23_gram1329_run0 : Option (Grid 12) := box27686_23_gram1329_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1329_run0_eq : (box27686_23_gram1327_right.bind (run row27686Orientation.signs 32 0x98b696758671762196b8617576218640983061a521738073a6536453769296726472635287a152a195715471637153715271427140519731503184a092a021a06370327032a76175a98397838173a073807391439043a072607287a175a15471a37153714371a2717031)) = box27686_23_gram1329_run0 := by decide +kernel

private def box27686_23_gram1329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1329_run0.bind (run row27686Orientation.signs 21 0x98b696758671762196b8617576218640983061a521738073a6536453769296726472635287a152a19571))).map Grid.toRows)
private def box27686_23_gram1329_run32 : Option (Grid 12) := box27686_23_gram1329_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1329_run32_eq : (box27686_23_gram1329_run0.bind (run row27686Orientation.signs 21 0x98b696758671762196b8617576218640983061a521738073a6536453769296726472635287a152a19571)) = box27686_23_gram1329_run32 := by decide +kernel

private theorem box27686_23_gram1329_run : box27686_23_gram1327_right.bind (run row27686Orientation.signs 53 0x98b696758671762196b8617576218640983061a521738073a6536453769296726472635287a152a195715471637153715271427140519731503184a092a021a06370327032a76175a98397838173a073807391439043a072607287a175a15471a37153714371a2717031) = box27686_23_gram1329_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b696758671762196b8617576218640983061a521738073a6536453769296726472635287a152a195715471637153715271427140519731503184a092a021a06370327032a76175a98397838173a073807391439043a072607287a175a15471a37153714371a2717031 box27686_23_gram1329_run0_eq (box27686_23_gram1329_run32_eq)

def box27686_23_gram1329 : Tree 12 := .close 53 0x98b696758671762196b8617576218640983061a521738073a6536453769296726472635287a152a195715471637153715271427140519731503184a092a021a06370327032a76175a98397838173a073807391439043a072607287a175a15471a37153714371a2717031
private theorem box27686_23_gram1329_checked : box27686_23_gram1329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1327_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1329_run (by decide +kernel)

def box27686_23_gram1327 : Tree 12 := .split 24 0x7653637284a0849043909830817380737653637287a1217376534051503132706320a0735073a0726072a37153717031 1 7 (-31734926331189) box27686_23_gram1328 box27686_23_gram1329
private theorem box27686_23_gram1327_checked : box27686_23_gram1327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1323_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1327_run box27686_23_gram1327_left_eq box27686_23_gram1327_right_eq box27686_23_gram1328_checked box27686_23_gram1329_checked

def box27686_23_gram1323 : Tree 12 := .split 2 0x547175a1 3 7 (107613615115600) box27686_23_gram1324 box27686_23_gram1327
private theorem box27686_23_gram1323_checked : box27686_23_gram1323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1315_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1323_run box27686_23_gram1323_left_eq box27686_23_gram1323_right_eq box27686_23_gram1324_checked box27686_23_gram1327_checked

def box27686_23_gram1315 : Tree 12 := .split 1 0x7031 1 10 (82972851789725) box27686_23_gram1316 box27686_23_gram1323
theorem box27686_23_gram1315_checked : box27686_23_gram1315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1309_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1315_run box27686_23_gram1315_left_eq box27686_23_gram1315_right_eq box27686_23_gram1316_checked box27686_23_gram1323_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

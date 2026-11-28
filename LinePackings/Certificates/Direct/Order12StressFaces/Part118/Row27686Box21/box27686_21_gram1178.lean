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
private def box27686_21_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1164_right.bind (run row27686Orientation.signs 5 0x3270a273a07254717031))).map Grid.toRows)
private def box27686_21_gram1178_run0 : Option (Grid 12) := box27686_21_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1178_run0_eq : (box27686_21_gram1164_right.bind (run row27686Orientation.signs 5 0x3270a273a07254717031)) = box27686_21_gram1178_run0 := by decide +kernel

private theorem box27686_21_gram1178_run : box27686_21_gram1164_right.bind (run row27686Orientation.signs 5 0x3270a273a07254717031) = box27686_21_gram1178_run0 :=
  box27686_21_gram1178_run0_eq

private def box27686_21_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1178_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram1178_left : Option (Grid 12) := box27686_21_gram1178_leftRows.map Grid.ofRows
private theorem box27686_21_gram1178_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1178_run0 0 0 1 10 (104969822908416) false = box27686_21_gram1178_left := by decide +kernel

private def box27686_21_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1178_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram1178_right : Option (Grid 12) := box27686_21_gram1178_rightRows.map Grid.ofRows
private theorem box27686_21_gram1178_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1178_run0 0 0 1 10 (104969822908416) true = box27686_21_gram1178_right := by decide +kernel

private def box27686_21_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1178_left.bind (run row27686Orientation.signs 5 0x547187a175a154a1a471))).map Grid.toRows)
private def box27686_21_gram1179_run0 : Option (Grid 12) := box27686_21_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1179_run0_eq : (box27686_21_gram1178_left.bind (run row27686Orientation.signs 5 0x547187a175a154a1a471)) = box27686_21_gram1179_run0 := by decide +kernel

private theorem box27686_21_gram1179_run : box27686_21_gram1178_left.bind (run row27686Orientation.signs 5 0x547187a175a154a1a471) = box27686_21_gram1179_run0 :=
  box27686_21_gram1179_run0_eq

private def box27686_21_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1179_run0 0 0 3 7 (106995350528191) false).map Grid.toRows)
private def box27686_21_gram1179_left : Option (Grid 12) := box27686_21_gram1179_leftRows.map Grid.ofRows
private theorem box27686_21_gram1179_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1179_run0 0 0 3 7 (106995350528191) false = box27686_21_gram1179_left := by decide +kernel

private def box27686_21_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1179_run0 0 0 3 7 (106995350528191) true).map Grid.toRows)
private def box27686_21_gram1179_right : Option (Grid 12) := box27686_21_gram1179_rightRows.map Grid.ofRows
private theorem box27686_21_gram1179_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1179_run0 0 0 3 7 (106995350528191) true = box27686_21_gram1179_right := by decide +kernel

private def box27686_21_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1179_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_21_gram1180_run0 : Option (Grid 12) := box27686_21_gram1180_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1180_run0_eq : (box27686_21_gram1179_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_21_gram1180_run0 := by decide +kernel

private theorem box27686_21_gram1180_run : box27686_21_gram1179_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_21_gram1180_run0 :=
  box27686_21_gram1180_run0_eq

private def box27686_21_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1180_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram1180_left : Option (Grid 12) := box27686_21_gram1180_leftRows.map Grid.ofRows
private theorem box27686_21_gram1180_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1180_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram1180_left := by decide +kernel

private def box27686_21_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1180_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram1180_right : Option (Grid 12) := box27686_21_gram1180_rightRows.map Grid.ofRows
private theorem box27686_21_gram1180_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1180_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram1180_right := by decide +kernel

private def box27686_21_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1180_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597539843867195418541762184a061a5849397838573817321738073a653765391436352547153714371405132709830632043a732a787a35273a07380735073a072607275a1a4715471a37153717031))).map Grid.toRows)
private def box27686_21_gram1181_run0 : Option (Grid 12) := box27686_21_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1181_run0_eq : (box27686_21_gram1180_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597539843867195418541762184a061a5849397838573817321738073a653765391436352547153714371405132709830632043a732a787a35273a07380735073a072607275a1a4715471a37153717031)) = box27686_21_gram1181_run0 := by decide +kernel

private def box27686_21_gram1181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1181_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b696758675637597539843867195418541762184a061a5))).map Grid.toRows)
private def box27686_21_gram1181_run32 : Option (Grid 12) := box27686_21_gram1181_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1181_run32_eq : (box27686_21_gram1181_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b696758675637597539843867195418541762184a061a5)) = box27686_21_gram1181_run32 := by decide +kernel

private theorem box27686_21_gram1181_run : box27686_21_gram1180_left.bind (run row27686Orientation.signs 47 0x63b996b8b39898b696758675637597539843867195418541762184a061a5849397838573817321738073a653765391436352547153714371405132709830632043a732a787a35273a07380735073a072607275a1a4715471a37153717031) = box27686_21_gram1181_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b696758675637597539843867195418541762184a061a5849397838573817321738073a653765391436352547153714371405132709830632043a732a787a35273a07380735073a072607275a1a4715471a37153717031 box27686_21_gram1181_run0_eq (box27686_21_gram1181_run32_eq)

def box27686_21_gram1181 : Tree 12 := .close 47 0x63b996b8b39898b696758675637597539843867195418541762184a061a5849397838573817321738073a653765391436352547153714371405132709830632043a732a787a35273a07380735073a072607275a1a4715471a37153717031
private theorem box27686_21_gram1181_checked : box27686_21_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1180_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1181_run (by decide +kernel)

private def box27686_21_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1180_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783867195417621983021a761a58573a27321738073a653765391436352547153713270632087a35273607275a1a371537143717031))).map Grid.toRows)
private def box27686_21_gram1182_run0 : Option (Grid 12) := box27686_21_gram1182_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1182_run0_eq : (box27686_21_gram1180_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783867195417621983021a761a58573a27321738073a653765391436352547153713270632087a35273607275a1a371537143717031)) = box27686_21_gram1182_run0 := by decide +kernel

private theorem box27686_21_gram1182_run : box27686_21_gram1180_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783867195417621983021a761a58573a27321738073a653765391436352547153713270632087a35273607275a1a371537143717031) = box27686_21_gram1182_run0 :=
  box27686_21_gram1182_run0_eq

def box27686_21_gram1182 : Tree 12 := .close 32 0x86b996b898b6967586759783867195417621983021a761a58573a27321738073a653765391436352547153713270632087a35273607275a1a371537143717031
private theorem box27686_21_gram1182_checked : box27686_21_gram1182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1180_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1182_run (by decide +kernel)

def box27686_21_gram1180 : Tree 12 := .split 2 0x32707031 1 7 (-30666260814936) box27686_21_gram1181 box27686_21_gram1182
private theorem box27686_21_gram1180_checked : box27686_21_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1179_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1180_run box27686_21_gram1180_left_eq box27686_21_gram1180_right_eq box27686_21_gram1181_checked box27686_21_gram1182_checked

private def box27686_21_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1179_right.bind (run row27686Orientation.signs 18 0x84a043907653405198302130632050a18490327032a7a07380735073a0726072a3717031))).map Grid.toRows)
private def box27686_21_gram1183_run0 : Option (Grid 12) := box27686_21_gram1183_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1183_run0_eq : (box27686_21_gram1179_right.bind (run row27686Orientation.signs 18 0x84a043907653405198302130632050a18490327032a7a07380735073a0726072a3717031)) = box27686_21_gram1183_run0 := by decide +kernel

private theorem box27686_21_gram1183_run : box27686_21_gram1179_right.bind (run row27686Orientation.signs 18 0x84a043907653405198302130632050a18490327032a7a07380735073a0726072a3717031) = box27686_21_gram1183_run0 :=
  box27686_21_gram1183_run0_eq

private def box27686_21_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1183_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram1183_left : Option (Grid 12) := box27686_21_gram1183_leftRows.map Grid.ofRows
private theorem box27686_21_gram1183_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1183_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram1183_left := by decide +kernel

private def box27686_21_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1183_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram1183_right : Option (Grid 12) := box27686_21_gram1183_rightRows.map Grid.ofRows
private theorem box27686_21_gram1183_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1183_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram1183_right := by decide +kernel

private def box27686_21_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1183_left.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b17696758675617597539843b792b78195418541762184a092a0b1a0b740213096b8b09821a761a58493b193978381739753a653984391439043635252a18571547153714371a27152714051954184a03270a94086402130b0a843a732a721a7a07380735073645391436472a072607287a175a184a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_21_gram1184_run0 : Option (Grid 12) := box27686_21_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1184_run0_eq : (box27686_21_gram1183_left.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b17696758675617597539843b792b78195418541762184a092a0b1a0b740213096b8b09821a761a58493b193978381739753a653984391439043635252a18571547153714371a27152714051954184a03270a94086402130b0a843a732a721a7a07380735073645391436472a072607287a175a184a1a4715471a371637153714371a2717031)) = box27686_21_gram1184_run0 := by decide +kernel

private def box27686_21_gram1184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1184_run0.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b17696758675617597539843b792b78195418541762184a092a0b1a0b740213096b8b09821a761a58493b193978381739753a653984391439043635252a18571547153714371))).map Grid.toRows)
private def box27686_21_gram1184_run32 : Option (Grid 12) := box27686_21_gram1184_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1184_run32_eq : (box27686_21_gram1184_run0.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b17696758675617597539843b792b78195418541762184a092a0b1a0b740213096b8b09821a761a58493b193978381739753a653984391439043635252a18571547153714371)) = box27686_21_gram1184_run32 := by decide +kernel

private def box27686_21_gram1184_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1184_run32.bind (run row27686Orientation.signs 9 0x31b991b8b398b198b19798b6b17696758675))).map Grid.toRows)
private def box27686_21_gram1184_run64 : Option (Grid 12) := box27686_21_gram1184_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1184_run64_eq : (box27686_21_gram1184_run32.bind (run row27686Orientation.signs 9 0x31b991b8b398b198b19798b6b17696758675)) = box27686_21_gram1184_run64 := by decide +kernel

private theorem box27686_21_gram1184_run : box27686_21_gram1183_left.bind (run row27686Orientation.signs 73 0x31b991b8b398b198b19798b6b17696758675617597539843b792b78195418541762184a092a0b1a0b740213096b8b09821a761a58493b193978381739753a653984391439043635252a18571547153714371a27152714051954184a03270a94086402130b0a843a732a721a7a07380735073645391436472a072607287a175a184a1a4715471a371637153714371a2717031) = box27686_21_gram1184_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x31b991b8b398b198b19798b6b17696758675617597539843b792b78195418541762184a092a0b1a0b740213096b8b09821a761a58493b193978381739753a653984391439043635252a18571547153714371a27152714051954184a03270a94086402130b0a843a732a721a7a07380735073645391436472a072607287a175a184a1a4715471a371637153714371a2717031 box27686_21_gram1184_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x31b991b8b398b198b19798b6b17696758675617597539843b792b78195418541762184a092a0b1a0b740213096b8b09821a761a58493b193978381739753a653984391439043635252a18571547153714371 box27686_21_gram1184_run32_eq (box27686_21_gram1184_run64_eq))

def box27686_21_gram1184 : Tree 12 := .close 73 0x31b991b8b398b198b19798b6b17696758675617597539843b792b78195418541762184a092a0b1a0b740213096b8b09821a761a58493b193978381739753a653984391439043635252a18571547153714371a27152714051954184a03270a94086402130b0a843a732a721a7a07380735073645391436472a072607287a175a184a1a4715471a371637153714371a2717031
private theorem box27686_21_gram1184_checked : box27686_21_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1183_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1184_run (by decide +kernel)

private def box27686_21_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1183_right.bind (run row27686Orientation.signs 32 0x96b898b69675867595719741762198a0213096b821a761a5978385738073a653635252a1a9715371a271527198a03270a9408640213032a721a787a3a9839783a07380736453914390436472a072607287a175a142a15471a371637153714371a2717031))).map Grid.toRows)
private def box27686_21_gram1185_run0 : Option (Grid 12) := box27686_21_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1185_run0_eq : (box27686_21_gram1183_right.bind (run row27686Orientation.signs 32 0x96b898b69675867595719741762198a0213096b821a761a5978385738073a653635252a1a9715371a271527198a03270a9408640213032a721a787a3a9839783a07380736453914390436472a072607287a175a142a15471a371637153714371a2717031)) = box27686_21_gram1185_run0 := by decide +kernel

private def box27686_21_gram1185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1185_run0.bind (run row27686Orientation.signs 18 0x96b898b69675867595719741762198a0213096b821a761a5978385738073a653635252a1))).map Grid.toRows)
private def box27686_21_gram1185_run32 : Option (Grid 12) := box27686_21_gram1185_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1185_run32_eq : (box27686_21_gram1185_run0.bind (run row27686Orientation.signs 18 0x96b898b69675867595719741762198a0213096b821a761a5978385738073a653635252a1)) = box27686_21_gram1185_run32 := by decide +kernel

private theorem box27686_21_gram1185_run : box27686_21_gram1183_right.bind (run row27686Orientation.signs 50 0x96b898b69675867595719741762198a0213096b821a761a5978385738073a653635252a1a9715371a271527198a03270a9408640213032a721a787a3a9839783a07380736453914390436472a072607287a175a142a15471a371637153714371a2717031) = box27686_21_gram1185_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x96b898b69675867595719741762198a0213096b821a761a5978385738073a653635252a1a9715371a271527198a03270a9408640213032a721a787a3a9839783a07380736453914390436472a072607287a175a142a15471a371637153714371a2717031 box27686_21_gram1185_run0_eq (box27686_21_gram1185_run32_eq)

def box27686_21_gram1185 : Tree 12 := .close 50 0x96b898b69675867595719741762198a0213096b821a761a5978385738073a653635252a1a9715371a271527198a03270a9408640213032a721a787a3a9839783a07380736453914390436472a072607287a175a142a15471a371637153714371a2717031
private theorem box27686_21_gram1185_checked : box27686_21_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1183_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1185_run (by decide +kernel)

def box27686_21_gram1183 : Tree 12 := .split 18 0x84a043907653405198302130632050a18490327032a7a07380735073a0726072a3717031 1 7 (-30666260814936) box27686_21_gram1184 box27686_21_gram1185
private theorem box27686_21_gram1183_checked : box27686_21_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1179_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1183_run box27686_21_gram1183_left_eq box27686_21_gram1183_right_eq box27686_21_gram1184_checked box27686_21_gram1185_checked

def box27686_21_gram1179 : Tree 12 := .split 5 0x547187a175a154a1a471 3 7 (106995350528191) box27686_21_gram1180 box27686_21_gram1183
private theorem box27686_21_gram1179_checked : box27686_21_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1178_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1179_run box27686_21_gram1179_left_eq box27686_21_gram1179_right_eq box27686_21_gram1180_checked box27686_21_gram1183_checked

private def box27686_21_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1178_right.bind (run row27686Orientation.signs 32 0x21a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a27121a7a2714051503121a75371a2718490213032a78073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_21_gram1186_run0 : Option (Grid 12) := box27686_21_gram1186_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1186_run0_eq : (box27686_21_gram1178_right.bind (run row27686Orientation.signs 32 0x21a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a27121a7a2714051503121a75371a2718490213032a78073507387a175a154a150a1a471a371)) = box27686_21_gram1186_run0 := by decide +kernel

private def box27686_21_gram1186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1186_run0.bind (run row27686Orientation.signs 8 0x21a7a2712130321021a7a27121303210))).map Grid.toRows)
private def box27686_21_gram1186_run32 : Option (Grid 12) := box27686_21_gram1186_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1186_run32_eq : (box27686_21_gram1186_run0.bind (run row27686Orientation.signs 8 0x21a7a2712130321021a7a27121303210)) = box27686_21_gram1186_run32 := by decide +kernel

private theorem box27686_21_gram1186_run : box27686_21_gram1178_right.bind (run row27686Orientation.signs 40 0x21a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a27121a7a2714051503121a75371a2718490213032a78073507387a175a154a150a1a471a371) = box27686_21_gram1186_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x21a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a27121a7a2714051503121a75371a2718490213032a78073507387a175a154a150a1a471a371 box27686_21_gram1186_run0_eq (box27686_21_gram1186_run32_eq)

private def box27686_21_gram1186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1186_run32 0 0 3 7 (106995350528191) false).map Grid.toRows)
private def box27686_21_gram1186_left : Option (Grid 12) := box27686_21_gram1186_leftRows.map Grid.ofRows
private theorem box27686_21_gram1186_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1186_run32 0 0 3 7 (106995350528191) false = box27686_21_gram1186_left := by decide +kernel

private def box27686_21_gram1186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1186_run32 0 0 3 7 (106995350528191) true).map Grid.toRows)
private def box27686_21_gram1186_right : Option (Grid 12) := box27686_21_gram1186_rightRows.map Grid.ofRows
private theorem box27686_21_gram1186_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1186_run32 0 0 3 7 (106995350528191) true = box27686_21_gram1186_right := by decide +kernel

private def box27686_21_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1186_left.bind (run row27686Orientation.signs 32 0x409898b696758671762184a0984097402130321086b996b821a79675867561759753a2714051954185418621762184a0984097402130321021a761a5857382738073a65376539143635252a150a1a2714051503184a0327021306320321043a732a721a787a35273a0738073a0726072a3715371a271703121303210))).map Grid.toRows)
private def box27686_21_gram1187_run0 : Option (Grid 12) := box27686_21_gram1187_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1187_run0_eq : (box27686_21_gram1186_left.bind (run row27686Orientation.signs 32 0x409898b696758671762184a0984097402130321086b996b821a79675867561759753a2714051954185418621762184a0984097402130321021a761a5857382738073a65376539143635252a150a1a2714051503184a0327021306320321043a732a721a787a35273a0738073a0726072a3715371a271703121303210)) = box27686_21_gram1187_run0 := by decide +kernel

private def box27686_21_gram1187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1187_run0.bind (run row27686Orientation.signs 30 0x409898b696758671762184a0984097402130321086b996b821a79675867561759753a2714051954185418621762184a0984097402130321021a761a5))).map Grid.toRows)
private def box27686_21_gram1187_run32 : Option (Grid 12) := box27686_21_gram1187_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1187_run32_eq : (box27686_21_gram1187_run0.bind (run row27686Orientation.signs 30 0x409898b696758671762184a0984097402130321086b996b821a79675867561759753a2714051954185418621762184a0984097402130321021a761a5)) = box27686_21_gram1187_run32 := by decide +kernel

private theorem box27686_21_gram1187_run : box27686_21_gram1186_left.bind (run row27686Orientation.signs 62 0x409898b696758671762184a0984097402130321086b996b821a79675867561759753a2714051954185418621762184a0984097402130321021a761a5857382738073a65376539143635252a150a1a2714051503184a0327021306320321043a732a721a787a35273a0738073a0726072a3715371a271703121303210) = box27686_21_gram1187_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x409898b696758671762184a0984097402130321086b996b821a79675867561759753a2714051954185418621762184a0984097402130321021a761a5857382738073a65376539143635252a150a1a2714051503184a0327021306320321043a732a721a787a35273a0738073a0726072a3715371a271703121303210 box27686_21_gram1187_run0_eq (box27686_21_gram1187_run32_eq)

def box27686_21_gram1187 : Tree 12 := .close 62 0x409898b696758671762184a0984097402130321086b996b821a79675867561759753a2714051954185418621762184a0984097402130321021a761a5857382738073a65376539143635252a150a1a2714051503184a0327021306320321043a732a721a787a35273a0738073a0726072a3715371a271703121303210
private theorem box27686_21_gram1187_checked : box27686_21_gram1187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1186_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1187_run (by decide +kernel)

private def box27686_21_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1186_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867598a387a385739753a3729541854186217621a32182a098402130321021a79143615252a1a271527184a0a940213043a732a7a0738073a371))).map Grid.toRows)
private def box27686_21_gram1188_run0 : Option (Grid 12) := box27686_21_gram1188_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1188_run0_eq : (box27686_21_gram1186_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867598a387a385739753a3729541854186217621a32182a098402130321021a79143615252a1a271527184a0a940213043a732a7a0738073a371)) = box27686_21_gram1188_run0 := by decide +kernel

private def box27686_21_gram1188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1188_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_21_gram1188_run32 : Option (Grid 12) := box27686_21_gram1188_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1188_run32_eq : (box27686_21_gram1188_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_21_gram1188_run32 := by decide +kernel

private theorem box27686_21_gram1188_run : box27686_21_gram1186_right.bind (run row27686Orientation.signs 33 0x86b996b898b69675867598a387a385739753a3729541854186217621a32182a098402130321021a79143615252a1a271527184a0a940213043a732a7a0738073a371) = box27686_21_gram1188_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b69675867598a387a385739753a3729541854186217621a32182a098402130321021a79143615252a1a271527184a0a940213043a732a7a0738073a371 box27686_21_gram1188_run0_eq (box27686_21_gram1188_run32_eq)

def box27686_21_gram1188 : Tree 12 := .close 33 0x86b996b898b69675867598a387a385739753a3729541854186217621a32182a098402130321021a79143615252a1a271527184a0a940213043a732a7a0738073a371
private theorem box27686_21_gram1188_checked : box27686_21_gram1188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1186_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1188_run (by decide +kernel)

def box27686_21_gram1186 : Tree 12 := .split 40 0x21a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a27121a7a2714051503121a75371a2718490213032a78073507387a175a154a150a1a471a371 3 7 (106995350528191) box27686_21_gram1187 box27686_21_gram1188
private theorem box27686_21_gram1186_checked : box27686_21_gram1186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1178_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1186_run box27686_21_gram1186_left_eq box27686_21_gram1186_right_eq box27686_21_gram1187_checked box27686_21_gram1188_checked

def box27686_21_gram1178 : Tree 12 := .split 5 0x3270a273a07254717031 1 10 (104969822908416) box27686_21_gram1179 box27686_21_gram1186
theorem box27686_21_gram1178_checked : box27686_21_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1164_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1178_run box27686_21_gram1178_left_eq box27686_21_gram1178_right_eq box27686_21_gram1179_checked box27686_21_gram1186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

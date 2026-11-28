module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box15.Bounds

/-! # Gram checks for row 30343 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_15_gram2_run : box30343_15_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_15_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_15_gram1_left

private def box30343_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram1_left 0 0 4 7 (-73375090687405) false).map Grid.toRows)
private def box30343_15_gram2_left : Option (Grid 12) := box30343_15_gram2_leftRows.map Grid.ofRows
private theorem box30343_15_gram2_left_eq : splitChild? row30343Orientation.signs box30343_15_gram1_left 0 0 4 7 (-73375090687405) false = box30343_15_gram2_left := by decide +kernel

private def box30343_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram1_left 0 0 4 7 (-73375090687405) true).map Grid.toRows)
private def box30343_15_gram2_right : Option (Grid 12) := box30343_15_gram2_rightRows.map Grid.ofRows
private theorem box30343_15_gram2_right_eq : splitChild? row30343Orientation.signs box30343_15_gram1_left 0 0 4 7 (-73375090687405) true = box30343_15_gram2_right := by decide +kernel

private def box30343_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram2_left.bind (run row30343Orientation.signs 10 0x74ba76a464a9a9b4ba7474baa9b84397a8b4ba74))).map Grid.toRows)
private def box30343_15_gram3_run0 : Option (Grid 12) := box30343_15_gram3_run0Rows.map Grid.ofRows
private theorem box30343_15_gram3_run0_eq : (box30343_15_gram2_left.bind (run row30343Orientation.signs 10 0x74ba76a464a9a9b4ba7474baa9b84397a8b4ba74)) = box30343_15_gram3_run0 := by decide +kernel

private theorem box30343_15_gram3_run : box30343_15_gram2_left.bind (run row30343Orientation.signs 10 0x74ba76a464a9a9b4ba7474baa9b84397a8b4ba74) = box30343_15_gram3_run0 :=
  box30343_15_gram3_run0_eq

private def box30343_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram3_run0 0 0 1 7 (-160112321607425) false).map Grid.toRows)
private def box30343_15_gram3_left : Option (Grid 12) := box30343_15_gram3_leftRows.map Grid.ofRows
private theorem box30343_15_gram3_left_eq : splitChild? row30343Orientation.signs box30343_15_gram3_run0 0 0 1 7 (-160112321607425) false = box30343_15_gram3_left := by decide +kernel

private def box30343_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram3_run0 0 0 1 7 (-160112321607425) true).map Grid.toRows)
private def box30343_15_gram3_right : Option (Grid 12) := box30343_15_gram3_rightRows.map Grid.ofRows
private theorem box30343_15_gram3_right_eq : splitChild? row30343Orientation.signs box30343_15_gram3_run0 0 0 1 7 (-160112321607425) true = box30343_15_gram3_right := by decide +kernel

private def box30343_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram3_left.bind (run row30343Orientation.signs 32 0x908775b491a47193709154717541a1b7908775b4a1b491a4b1547193709154717541a1b7908775b4a1b491a4b154719354717541a1b7319775b491a47193a1b4b15454717541a1b7a9b497b487b475b491a4a894ba74b15471935471754174baa9b475b491a4ba74a17471935471754174ba43b88097b387a9b487b475b491a4ba74a1747193547190714071754174baa9b497b491a49084ba74a174b07380435471407175417041))).map Grid.toRows)
private def box30343_15_gram4_run0 : Option (Grid 12) := box30343_15_gram4_run0Rows.map Grid.ofRows
private theorem box30343_15_gram4_run0_eq : (box30343_15_gram3_left.bind (run row30343Orientation.signs 32 0x908775b491a47193709154717541a1b7908775b4a1b491a4b1547193709154717541a1b7908775b4a1b491a4b154719354717541a1b7319775b491a47193a1b4b15454717541a1b7a9b497b487b475b491a4a894ba74b15471935471754174baa9b475b491a4ba74a17471935471754174ba43b88097b387a9b487b475b491a4ba74a1747193547190714071754174baa9b497b491a49084ba74a174b07380435471407175417041)) = box30343_15_gram4_run0 := by decide +kernel

private def box30343_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram4_run0.bind (run row30343Orientation.signs 32 0x908775b491a47193709154717541a1b7908775b4a1b491a4b1547193709154717541a1b7908775b4a1b491a4b154719354717541a1b7319775b491a47193a1b4b15454717541a1b7a9b497b487b475b491a4a894ba74b15471935471754174baa9b475b491a4ba74))).map Grid.toRows)
private def box30343_15_gram4_run32 : Option (Grid 12) := box30343_15_gram4_run32Rows.map Grid.ofRows
private theorem box30343_15_gram4_run32_eq : (box30343_15_gram4_run0.bind (run row30343Orientation.signs 32 0x908775b491a47193709154717541a1b7908775b4a1b491a4b1547193709154717541a1b7908775b4a1b491a4b154719354717541a1b7319775b491a47193a1b4b15454717541a1b7a9b497b487b475b491a4a894ba74b15471935471754174baa9b475b491a4ba74)) = box30343_15_gram4_run32 := by decide +kernel

private def box30343_15_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram4_run32.bind (run row30343Orientation.signs 20 0x908775b491a47193709154717541a1b7908775b4a1b491a4b1547193709154717541a1b7908775b4))).map Grid.toRows)
private def box30343_15_gram4_run64 : Option (Grid 12) := box30343_15_gram4_run64Rows.map Grid.ofRows
private theorem box30343_15_gram4_run64_eq : (box30343_15_gram4_run32.bind (run row30343Orientation.signs 20 0x908775b491a47193709154717541a1b7908775b4a1b491a4b1547193709154717541a1b7908775b4)) = box30343_15_gram4_run64 := by decide +kernel

private theorem box30343_15_gram4_run : box30343_15_gram3_left.bind (run row30343Orientation.signs 84 0x908775b491a47193709154717541a1b7908775b4a1b491a4b1547193709154717541a1b7908775b4a1b491a4b154719354717541a1b7319775b491a47193a1b4b15454717541a1b7a9b497b487b475b491a4a894ba74b15471935471754174baa9b475b491a4ba74a17471935471754174ba43b88097b387a9b487b475b491a4ba74a1747193547190714071754174baa9b497b491a49084ba74a174b07380435471407175417041) = box30343_15_gram4_run64 :=
  run_from_eq row30343Orientation.signs 32 52 0x908775b491a47193709154717541a1b7908775b4a1b491a4b1547193709154717541a1b7908775b4a1b491a4b154719354717541a1b7319775b491a47193a1b4b15454717541a1b7a9b497b487b475b491a4a894ba74b15471935471754174baa9b475b491a4ba74a17471935471754174ba43b88097b387a9b487b475b491a4ba74a1747193547190714071754174baa9b497b491a49084ba74a174b07380435471407175417041 box30343_15_gram4_run0_eq (run_from_eq row30343Orientation.signs 32 20 0x908775b491a47193709154717541a1b7908775b4a1b491a4b1547193709154717541a1b7908775b4a1b491a4b154719354717541a1b7319775b491a47193a1b4b15454717541a1b7a9b497b487b475b491a4a894ba74b15471935471754174baa9b475b491a4ba74 box30343_15_gram4_run32_eq (box30343_15_gram4_run64_eq))

private def box30343_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram4_run64 0 0 4 7 (-86103531408041) false).map Grid.toRows)
private def box30343_15_gram4_left : Option (Grid 12) := box30343_15_gram4_leftRows.map Grid.ofRows
private theorem box30343_15_gram4_left_eq : splitChild? row30343Orientation.signs box30343_15_gram4_run64 0 0 4 7 (-86103531408041) false = box30343_15_gram4_left := by decide +kernel

private def box30343_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram4_run64 0 0 4 7 (-86103531408041) true).map Grid.toRows)
private def box30343_15_gram4_right : Option (Grid 12) := box30343_15_gram4_rightRows.map Grid.ofRows
private theorem box30343_15_gram4_right_eq : splitChild? row30343Orientation.signs box30343_15_gram4_run64 0 0 4 7 (-86103531408041) true = box30343_15_gram4_right := by decide +kernel

private def box30343_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram4_left.bind (run row30343Orientation.signs 21 0x709697b4605274ba50ba76a865a8b0a8a0879087a8b497b487b4a5b485b4ba74b074a0745471a0414031))).map Grid.toRows)
private def box30343_15_gram5_run0 : Option (Grid 12) := box30343_15_gram5_run0Rows.map Grid.ofRows
private theorem box30343_15_gram5_run0_eq : (box30343_15_gram4_left.bind (run row30343Orientation.signs 21 0x709697b4605274ba50ba76a865a8b0a8a0879087a8b497b487b4a5b485b4ba74b074a0745471a0414031)) = box30343_15_gram5_run0 := by decide +kernel

private theorem box30343_15_gram5_run : box30343_15_gram4_left.bind (run row30343Orientation.signs 21 0x709697b4605274ba50ba76a865a8b0a8a0879087a8b497b487b4a5b485b4ba74b074a0745471a0414031) = box30343_15_gram5_run0 :=
  box30343_15_gram5_run0_eq

def box30343_15_gram5 : Tree 12 := .close 21 0x709697b4605274ba50ba76a865a8b0a8a0879087a8b497b487b4a5b485b4ba74b074a0745471a0414031
private theorem box30343_15_gram5_checked : box30343_15_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box30343_15_gram5_run (by decide +kernel)

private def box30343_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram4_right.bind (run row30343Orientation.signs 32 0x908790a6709380736052a041403193b843b865a8a5b731b750b7b387b0879087a9b4a8b497b487b4a5b485b475b4a1b471b4ba74b174a174b15470915471b0717541))).map Grid.toRows)
private def box30343_15_gram6_run0 : Option (Grid 12) := box30343_15_gram6_run0Rows.map Grid.ofRows
private theorem box30343_15_gram6_run0_eq : (box30343_15_gram4_right.bind (run row30343Orientation.signs 32 0x908790a6709380736052a041403193b843b865a8a5b731b750b7b387b0879087a9b4a8b497b487b4a5b485b475b4a1b471b4ba74b174a174b15470915471b0717541)) = box30343_15_gram6_run0 := by decide +kernel

private def box30343_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram6_run0.bind (run row30343Orientation.signs 1 0x9087))).map Grid.toRows)
private def box30343_15_gram6_run32 : Option (Grid 12) := box30343_15_gram6_run32Rows.map Grid.ofRows
private theorem box30343_15_gram6_run32_eq : (box30343_15_gram6_run0.bind (run row30343Orientation.signs 1 0x9087)) = box30343_15_gram6_run32 := by decide +kernel

private theorem box30343_15_gram6_run : box30343_15_gram4_right.bind (run row30343Orientation.signs 33 0x908790a6709380736052a041403193b843b865a8a5b731b750b7b387b0879087a9b4a8b497b487b4a5b485b475b4a1b471b4ba74b174a174b15470915471b0717541) = box30343_15_gram6_run32 :=
  run_from_eq row30343Orientation.signs 32 1 0x908790a6709380736052a041403193b843b865a8a5b731b750b7b387b0879087a9b4a8b497b487b4a5b485b475b4a1b471b4ba74b174a174b15470915471b0717541 box30343_15_gram6_run0_eq (box30343_15_gram6_run32_eq)

def box30343_15_gram6 : Tree 12 := .close 33 0x908790a6709380736052a041403193b843b865a8a5b731b750b7b387b0879087a9b4a8b497b487b4a5b485b475b4a1b471b4ba74b174a174b15470915471b0717541
private theorem box30343_15_gram6_checked : box30343_15_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram6_run (by decide +kernel)

def box30343_15_gram4 : Tree 12 := .split 84 0x908775b491a47193709154717541a1b7908775b4a1b491a4b1547193709154717541a1b7908775b4a1b491a4b154719354717541a1b7319775b491a47193a1b4b15454717541a1b7a9b497b487b475b491a4a894ba74b15471935471754174baa9b475b491a4ba74a17471935471754174ba43b88097b387a9b487b475b491a4ba74a1747193547190714071754174baa9b497b491a49084ba74a174b07380435471407175417041 4 7 (-86103531408041) box30343_15_gram5 box30343_15_gram6
private theorem box30343_15_gram4_checked : box30343_15_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram4_run box30343_15_gram4_left_eq box30343_15_gram4_right_eq box30343_15_gram5_checked box30343_15_gram6_checked

private def box30343_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram3_right.bind (run row30343Orientation.signs 32 0x75b4547175b4547175b4547175b4547175b4547175b45471a9b475b4a894ba745471403174ba43b83197b387a9b497b487b475b491a4ba74a174547174baa9b475b481a4a894ba74a174547174baba74))).map Grid.toRows)
private def box30343_15_gram7_run0 : Option (Grid 12) := box30343_15_gram7_run0Rows.map Grid.ofRows
private theorem box30343_15_gram7_run0_eq : (box30343_15_gram3_right.bind (run row30343Orientation.signs 32 0x75b4547175b4547175b4547175b4547175b4547175b45471a9b475b4a894ba745471403174ba43b83197b387a9b497b487b475b491a4ba74a174547174baa9b475b481a4a894ba74a174547174baba74)) = box30343_15_gram7_run0 := by decide +kernel

private def box30343_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram7_run0.bind (run row30343Orientation.signs 8 0x75b4547175b4547175b4547175b45471))).map Grid.toRows)
private def box30343_15_gram7_run32 : Option (Grid 12) := box30343_15_gram7_run32Rows.map Grid.ofRows
private theorem box30343_15_gram7_run32_eq : (box30343_15_gram7_run0.bind (run row30343Orientation.signs 8 0x75b4547175b4547175b4547175b45471)) = box30343_15_gram7_run32 := by decide +kernel

private theorem box30343_15_gram7_run : box30343_15_gram3_right.bind (run row30343Orientation.signs 40 0x75b4547175b4547175b4547175b4547175b4547175b45471a9b475b4a894ba745471403174ba43b83197b387a9b497b487b475b491a4ba74a174547174baa9b475b481a4a894ba74a174547174baba74) = box30343_15_gram7_run32 :=
  run_from_eq row30343Orientation.signs 32 8 0x75b4547175b4547175b4547175b4547175b4547175b45471a9b475b4a894ba745471403174ba43b83197b387a9b497b487b475b491a4ba74a174547174baa9b475b481a4a894ba74a174547174baba74 box30343_15_gram7_run0_eq (box30343_15_gram7_run32_eq)

private def box30343_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram7_run32 0 0 4 7 (-86103531408041) false).map Grid.toRows)
private def box30343_15_gram7_left : Option (Grid 12) := box30343_15_gram7_leftRows.map Grid.ofRows
private theorem box30343_15_gram7_left_eq : splitChild? row30343Orientation.signs box30343_15_gram7_run32 0 0 4 7 (-86103531408041) false = box30343_15_gram7_left := by decide +kernel

private def box30343_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram7_run32 0 0 4 7 (-86103531408041) true).map Grid.toRows)
private def box30343_15_gram7_right : Option (Grid 12) := box30343_15_gram7_rightRows.map Grid.ofRows
private theorem box30343_15_gram7_right_eq : splitChild? row30343Orientation.signs box30343_15_gram7_run32 0 0 4 7 (-86103531408041) true = box30343_15_gram7_right := by decide +kernel

private def box30343_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram7_left.bind (run row30343Orientation.signs 32 0x80535062652085ba65a853b76097b3879087508790a68076a9b497b487b4a5b475b4ba7450626052a0417041403185ba74ba43b876a865a8b387508787b4a5b485b475b4ba74a174547170418031))).map Grid.toRows)
private def box30343_15_gram8_run0 : Option (Grid 12) := box30343_15_gram8_run0Rows.map Grid.ofRows
private theorem box30343_15_gram8_run0_eq : (box30343_15_gram7_left.bind (run row30343Orientation.signs 32 0x80535062652085ba65a853b76097b3879087508790a68076a9b497b487b4a5b475b4ba7450626052a0417041403185ba74ba43b876a865a8b387508787b4a5b485b475b4ba74a174547170418031)) = box30343_15_gram8_run0 := by decide +kernel

private def box30343_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram8_run0.bind (run row30343Orientation.signs 7 0x80535062652085ba65a853b76097))).map Grid.toRows)
private def box30343_15_gram8_run32 : Option (Grid 12) := box30343_15_gram8_run32Rows.map Grid.ofRows
private theorem box30343_15_gram8_run32_eq : (box30343_15_gram8_run0.bind (run row30343Orientation.signs 7 0x80535062652085ba65a853b76097)) = box30343_15_gram8_run32 := by decide +kernel

private theorem box30343_15_gram8_run : box30343_15_gram7_left.bind (run row30343Orientation.signs 39 0x80535062652085ba65a853b76097b3879087508790a68076a9b497b487b4a5b475b4ba7450626052a0417041403185ba74ba43b876a865a8b387508787b4a5b485b475b4ba74a174547170418031) = box30343_15_gram8_run32 :=
  run_from_eq row30343Orientation.signs 32 7 0x80535062652085ba65a853b76097b3879087508790a68076a9b497b487b4a5b475b4ba7450626052a0417041403185ba74ba43b876a865a8b387508787b4a5b485b475b4ba74a174547170418031 box30343_15_gram8_run0_eq (box30343_15_gram8_run32_eq)

def box30343_15_gram8 : Tree 12 := .close 39 0x80535062652085ba65a853b76097b3879087508790a68076a9b497b487b4a5b475b4ba7450626052a0417041403185ba74ba43b876a865a8b387508787b4a5b485b475b4ba74a174547170418031
private theorem box30343_15_gram8_checked : box30343_15_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box30343_15_gram8_run (by decide +kernel)

private def box30343_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram7_right.bind (run row30343Orientation.signs 32 0x8053506260915341543131906180613085ba86a961a965a853b78097908790a6a5b475b481b491a4a894b1547093a0738073605263915471a041904190318031403185ba86a961a9a3b893b843b865a861a831b7b3875087a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b154547170418031))).map Grid.toRows)
private def box30343_15_gram9_run0 : Option (Grid 12) := box30343_15_gram9_run0Rows.map Grid.ofRows
private theorem box30343_15_gram9_run0_eq : (box30343_15_gram7_right.bind (run row30343Orientation.signs 32 0x8053506260915341543131906180613085ba86a961a965a853b78097908790a6a5b475b481b491a4a894b1547093a0738073605263915471a041904190318031403185ba86a961a9a3b893b843b865a861a831b7b3875087a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b154547170418031)) = box30343_15_gram9_run0 := by decide +kernel

private def box30343_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram9_run0.bind (run row30343Orientation.signs 29 0x8053506260915341543131906180613085ba86a961a965a853b78097908790a6a5b475b481b491a4a894b1547093a0738073605263915471a041))).map Grid.toRows)
private def box30343_15_gram9_run32 : Option (Grid 12) := box30343_15_gram9_run32Rows.map Grid.ofRows
private theorem box30343_15_gram9_run32_eq : (box30343_15_gram9_run0.bind (run row30343Orientation.signs 29 0x8053506260915341543131906180613085ba86a961a965a853b78097908790a6a5b475b481b491a4a894b1547093a0738073605263915471a041)) = box30343_15_gram9_run32 := by decide +kernel

private theorem box30343_15_gram9_run : box30343_15_gram7_right.bind (run row30343Orientation.signs 61 0x8053506260915341543131906180613085ba86a961a965a853b78097908790a6a5b475b481b491a4a894b1547093a0738073605263915471a041904190318031403185ba86a961a9a3b893b843b865a861a831b7b3875087a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b154547170418031) = box30343_15_gram9_run32 :=
  run_from_eq row30343Orientation.signs 32 29 0x8053506260915341543131906180613085ba86a961a965a853b78097908790a6a5b475b481b491a4a894b1547093a0738073605263915471a041904190318031403185ba86a961a9a3b893b843b865a861a831b7b3875087a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b154547170418031 box30343_15_gram9_run0_eq (box30343_15_gram9_run32_eq)

def box30343_15_gram9 : Tree 12 := .close 61 0x8053506260915341543131906180613085ba86a961a965a853b78097908790a6a5b475b481b491a4a894b1547093a0738073605263915471a041904190318031403185ba86a961a9a3b893b843b865a861a831b7b3875087a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b154547170418031
private theorem box30343_15_gram9_checked : box30343_15_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram9_run (by decide +kernel)

def box30343_15_gram7 : Tree 12 := .split 40 0x75b4547175b4547175b4547175b4547175b4547175b45471a9b475b4a894ba745471403174ba43b83197b387a9b497b487b475b491a4ba74a174547174baa9b475b481a4a894ba74a174547174baba74 4 7 (-86103531408041) box30343_15_gram8 box30343_15_gram9
private theorem box30343_15_gram7_checked : box30343_15_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box30343_15_gram7_run box30343_15_gram7_left_eq box30343_15_gram7_right_eq box30343_15_gram8_checked box30343_15_gram9_checked

def box30343_15_gram3 : Tree 12 := .split 10 0x74ba76a464a9a9b4ba7474baa9b84397a8b4ba74 1 7 (-160112321607425) box30343_15_gram4 box30343_15_gram7
private theorem box30343_15_gram3_checked : box30343_15_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram3_run box30343_15_gram3_left_eq box30343_15_gram3_right_eq box30343_15_gram4_checked box30343_15_gram7_checked

private def box30343_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram2_right.bind (run row30343Orientation.signs 8 0x754154b1b15454b1b15454b18794b174))).map Grid.toRows)
private def box30343_15_gram10_run0 : Option (Grid 12) := box30343_15_gram10_run0Rows.map Grid.ofRows
private theorem box30343_15_gram10_run0_eq : (box30343_15_gram2_right.bind (run row30343Orientation.signs 8 0x754154b1b15454b1b15454b18794b174)) = box30343_15_gram10_run0 := by decide +kernel

private theorem box30343_15_gram10_run : box30343_15_gram2_right.bind (run row30343Orientation.signs 8 0x754154b1b15454b1b15454b18794b174) = box30343_15_gram10_run0 :=
  box30343_15_gram10_run0_eq

private def box30343_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram10_run0 0 0 1 7 (-161575806020245) false).map Grid.toRows)
private def box30343_15_gram10_left : Option (Grid 12) := box30343_15_gram10_leftRows.map Grid.ofRows
private theorem box30343_15_gram10_left_eq : splitChild? row30343Orientation.signs box30343_15_gram10_run0 0 0 1 7 (-161575806020245) false = box30343_15_gram10_left := by decide +kernel

private def box30343_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram10_run0 0 0 1 7 (-161575806020245) true).map Grid.toRows)
private def box30343_15_gram10_right : Option (Grid 12) := box30343_15_gram10_rightRows.map Grid.ofRows
private theorem box30343_15_gram10_right_eq : splitChild? row30343Orientation.signs box30343_15_gram10_run0 0 0 1 7 (-161575806020245) true = box30343_15_gram10_right := by decide +kernel

private def box30343_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram10_left.bind (run row30343Orientation.signs 20 0x71b4b1545431531043b853b731b7b38787b475b4b374b17454717451504175b45471437140717541))).map Grid.toRows)
private def box30343_15_gram11_run0 : Option (Grid 12) := box30343_15_gram11_run0Rows.map Grid.ofRows
private theorem box30343_15_gram11_run0_eq : (box30343_15_gram10_left.bind (run row30343Orientation.signs 20 0x71b4b1545431531043b853b731b7b38787b475b4b374b17454717451504175b45471437140717541)) = box30343_15_gram11_run0 := by decide +kernel

private theorem box30343_15_gram11_run : box30343_15_gram10_left.bind (run row30343Orientation.signs 20 0x71b4b1545431531043b853b731b7b38787b475b4b374b17454717451504175b45471437140717541) = box30343_15_gram11_run0 :=
  box30343_15_gram11_run0_eq

def box30343_15_gram11 : Tree 12 := .close 20 0x71b4b1545431531043b853b731b7b38787b475b4b374b17454717451504175b45471437140717541
private theorem box30343_15_gram11_checked : box30343_15_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box30343_15_gram11_run (by decide +kernel)

private def box30343_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram10_right.bind (run row30343Orientation.signs 32 0xa096a9b4ba746052a08190817451a04165a89087508787b4a5b485b475b4a1b481b491a4a8949084ba74b174a174b1547083807340815471407174517541803131b7b387a9b487b475b481b471b4ba74b154807354717451754181b9a9b8a8b497b487b475b491b471b4ba74b174b15454717451754175b454717451754175b45471754175b45471))).map Grid.toRows)
private def box30343_15_gram12_run0 : Option (Grid 12) := box30343_15_gram12_run0Rows.map Grid.ofRows
private theorem box30343_15_gram12_run0_eq : (box30343_15_gram10_right.bind (run row30343Orientation.signs 32 0xa096a9b4ba746052a08190817451a04165a89087508787b4a5b485b475b4a1b481b491a4a8949084ba74b174a174b1547083807340815471407174517541803131b7b387a9b487b475b481b471b4ba74b154807354717451754181b9a9b8a8b497b487b475b491b471b4ba74b174b15454717451754175b454717451754175b45471754175b45471)) = box30343_15_gram12_run0 := by decide +kernel

private def box30343_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram12_run0.bind (run row30343Orientation.signs 32 0xa096a9b4ba746052a08190817451a04165a89087508787b4a5b485b475b4a1b481b491a4a8949084ba74b174a174b1547083807340815471407174517541803131b7b387a9b487b4))).map Grid.toRows)
private def box30343_15_gram12_run32 : Option (Grid 12) := box30343_15_gram12_run32Rows.map Grid.ofRows
private theorem box30343_15_gram12_run32_eq : (box30343_15_gram12_run0.bind (run row30343Orientation.signs 32 0xa096a9b4ba746052a08190817451a04165a89087508787b4a5b485b475b4a1b481b491a4a8949084ba74b174a174b1547083807340815471407174517541803131b7b387a9b487b4)) = box30343_15_gram12_run32 := by decide +kernel

private def box30343_15_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram12_run32.bind (run row30343Orientation.signs 4 0xa096a9b4ba746052))).map Grid.toRows)
private def box30343_15_gram12_run64 : Option (Grid 12) := box30343_15_gram12_run64Rows.map Grid.ofRows
private theorem box30343_15_gram12_run64_eq : (box30343_15_gram12_run32.bind (run row30343Orientation.signs 4 0xa096a9b4ba746052)) = box30343_15_gram12_run64 := by decide +kernel

private theorem box30343_15_gram12_run : box30343_15_gram10_right.bind (run row30343Orientation.signs 68 0xa096a9b4ba746052a08190817451a04165a89087508787b4a5b485b475b4a1b481b491a4a8949084ba74b174a174b1547083807340815471407174517541803131b7b387a9b487b475b481b471b4ba74b154807354717451754181b9a9b8a8b497b487b475b491b471b4ba74b174b15454717451754175b454717451754175b45471754175b45471) = box30343_15_gram12_run64 :=
  run_from_eq row30343Orientation.signs 32 36 0xa096a9b4ba746052a08190817451a04165a89087508787b4a5b485b475b4a1b481b491a4a8949084ba74b174a174b1547083807340815471407174517541803131b7b387a9b487b475b481b471b4ba74b154807354717451754181b9a9b8a8b497b487b475b491b471b4ba74b174b15454717451754175b454717451754175b45471754175b45471 box30343_15_gram12_run0_eq (run_from_eq row30343Orientation.signs 32 4 0xa096a9b4ba746052a08190817451a04165a89087508787b4a5b485b475b4a1b481b491a4a8949084ba74b174a174b1547083807340815471407174517541803131b7b387a9b487b4 box30343_15_gram12_run32_eq (box30343_15_gram12_run64_eq))

def box30343_15_gram12 : Tree 12 := .close 68 0xa096a9b4ba746052a08190817451a04165a89087508787b4a5b485b475b4a1b481b491a4a8949084ba74b174a174b1547083807340815471407174517541803131b7b387a9b487b475b481b471b4ba74b154807354717451754181b9a9b8a8b497b487b475b491b471b4ba74b174b15454717451754175b454717451754175b45471754175b45471
private theorem box30343_15_gram12_checked : box30343_15_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram12_run (by decide +kernel)

def box30343_15_gram10 : Tree 12 := .split 8 0x754154b1b15454b1b15454b18794b174 1 7 (-161575806020245) box30343_15_gram11 box30343_15_gram12
private theorem box30343_15_gram10_checked : box30343_15_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box30343_15_gram10_run box30343_15_gram10_left_eq box30343_15_gram10_right_eq box30343_15_gram11_checked box30343_15_gram12_checked

def box30343_15_gram2 : Tree 12 := .split 0 0x0 4 7 (-73375090687405) box30343_15_gram3 box30343_15_gram10
theorem box30343_15_gram2_checked : box30343_15_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram2_run box30343_15_gram2_left_eq box30343_15_gram2_right_eq box30343_15_gram3_checked box30343_15_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

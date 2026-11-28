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
private theorem box30343_15_gram13_run : box30343_15_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_15_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_15_gram1_right

private def box30343_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram1_right 0 0 4 7 (-73375090687405) false).map Grid.toRows)
private def box30343_15_gram13_left : Option (Grid 12) := box30343_15_gram13_leftRows.map Grid.ofRows
private theorem box30343_15_gram13_left_eq : splitChild? row30343Orientation.signs box30343_15_gram1_right 0 0 4 7 (-73375090687405) false = box30343_15_gram13_left := by decide +kernel

private def box30343_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram1_right 0 0 4 7 (-73375090687405) true).map Grid.toRows)
private def box30343_15_gram13_right : Option (Grid 12) := box30343_15_gram13_rightRows.map Grid.ofRows
private theorem box30343_15_gram13_right_eq : splitChild? row30343Orientation.signs box30343_15_gram1_right 0 0 4 7 (-73375090687405) true = box30343_15_gram13_right := by decide +kernel

private def box30343_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram13_left.bind (run row30343Orientation.signs 11 0x74ba7694ba7474ba64a9a9b4ba7474baba7474baba74))).map Grid.toRows)
private def box30343_15_gram14_run0 : Option (Grid 12) := box30343_15_gram14_run0Rows.map Grid.ofRows
private theorem box30343_15_gram14_run0_eq : (box30343_15_gram13_left.bind (run row30343Orientation.signs 11 0x74ba7694ba7474ba64a9a9b4ba7474baba7474baba74)) = box30343_15_gram14_run0 := by decide +kernel

private theorem box30343_15_gram14_run : box30343_15_gram13_left.bind (run row30343Orientation.signs 11 0x74ba7694ba7474ba64a9a9b4ba7474baba7474baba74) = box30343_15_gram14_run0 :=
  box30343_15_gram14_run0_eq

private def box30343_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram14_run0 0 0 1 7 (-114400829876002) false).map Grid.toRows)
private def box30343_15_gram14_left : Option (Grid 12) := box30343_15_gram14_leftRows.map Grid.ofRows
private theorem box30343_15_gram14_left_eq : splitChild? row30343Orientation.signs box30343_15_gram14_run0 0 0 1 7 (-114400829876002) false = box30343_15_gram14_left := by decide +kernel

private def box30343_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram14_run0 0 0 1 7 (-114400829876002) true).map Grid.toRows)
private def box30343_15_gram14_right : Option (Grid 12) := box30343_15_gram14_rightRows.map Grid.ofRows
private theorem box30343_15_gram14_right_eq : splitChild? row30343Orientation.signs box30343_15_gram14_run0 0 0 1 7 (-114400829876002) true = box30343_15_gram14_right := by decide +kernel

private def box30343_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram14_left.bind (run row30343Orientation.signs 30 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b454714071704174ba75b4a894ba74547174baa9b475b4ba74547174baba74))).map Grid.toRows)
private def box30343_15_gram15_run0 : Option (Grid 12) := box30343_15_gram15_run0Rows.map Grid.ofRows
private theorem box30343_15_gram15_run0_eq : (box30343_15_gram14_left.bind (run row30343Orientation.signs 30 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b454714071704174ba75b4a894ba74547174baa9b475b4ba74547174baba74)) = box30343_15_gram15_run0 := by decide +kernel

private theorem box30343_15_gram15_run : box30343_15_gram14_left.bind (run row30343Orientation.signs 30 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b454714071704174ba75b4a894ba74547174baa9b475b4ba74547174baba74) = box30343_15_gram15_run0 :=
  box30343_15_gram15_run0_eq

private def box30343_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram15_run0 0 0 4 7 (-86103531408041) false).map Grid.toRows)
private def box30343_15_gram15_left : Option (Grid 12) := box30343_15_gram15_leftRows.map Grid.ofRows
private theorem box30343_15_gram15_left_eq : splitChild? row30343Orientation.signs box30343_15_gram15_run0 0 0 4 7 (-86103531408041) false = box30343_15_gram15_left := by decide +kernel

private def box30343_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram15_run0 0 0 4 7 (-86103531408041) true).map Grid.toRows)
private def box30343_15_gram15_right : Option (Grid 12) := box30343_15_gram15_rightRows.map Grid.ofRows
private theorem box30343_15_gram15_right_eq : splitChild? row30343Orientation.signs box30343_15_gram15_run0 0 0 4 7 (-86103531408041) true = box30343_15_gram15_right := by decide +kernel

private def box30343_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram15_left.bind (run row30343Orientation.signs 32 0x431040b943b83197b38790a697b487b4a0b460b491a4b0544053b043904350435062605254714071a05190415041403174ba64a993b843b8b6a865a853b73197b3876087a9b497b487b4a5b475b476a491a4a894ba74a174b083804354714071704185ba74ba86a964a993b843b876a8b387a9b4a8b487b4a5b475b4ba745471))).map Grid.toRows)
private def box30343_15_gram16_run0 : Option (Grid 12) := box30343_15_gram16_run0Rows.map Grid.ofRows
private theorem box30343_15_gram16_run0_eq : (box30343_15_gram15_left.bind (run row30343Orientation.signs 32 0x431040b943b83197b38790a697b487b4a0b460b491a4b0544053b043904350435062605254714071a05190415041403174ba64a993b843b8b6a865a853b73197b3876087a9b497b487b4a5b475b476a491a4a894ba74a174b083804354714071704185ba74ba86a964a993b843b876a8b387a9b4a8b487b4a5b475b4ba745471)) = box30343_15_gram16_run0 := by decide +kernel

private def box30343_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram16_run0.bind (run row30343Orientation.signs 32 0x431040b943b83197b38790a697b487b4a0b460b491a4b0544053b043904350435062605254714071a05190415041403174ba64a993b843b8b6a865a853b73197))).map Grid.toRows)
private def box30343_15_gram16_run32 : Option (Grid 12) := box30343_15_gram16_run32Rows.map Grid.ofRows
private theorem box30343_15_gram16_run32_eq : (box30343_15_gram16_run0.bind (run row30343Orientation.signs 32 0x431040b943b83197b38790a697b487b4a0b460b491a4b0544053b043904350435062605254714071a05190415041403174ba64a993b843b8b6a865a853b73197)) = box30343_15_gram16_run32 := by decide +kernel

private theorem box30343_15_gram16_run : box30343_15_gram15_left.bind (run row30343Orientation.signs 64 0x431040b943b83197b38790a697b487b4a0b460b491a4b0544053b043904350435062605254714071a05190415041403174ba64a993b843b8b6a865a853b73197b3876087a9b497b487b4a5b475b476a491a4a894ba74a174b083804354714071704185ba74ba86a964a993b843b876a8b387a9b4a8b487b4a5b475b4ba745471) = box30343_15_gram16_run32 :=
  run_from_eq row30343Orientation.signs 32 32 0x431040b943b83197b38790a697b487b4a0b460b491a4b0544053b043904350435062605254714071a05190415041403174ba64a993b843b8b6a865a853b73197b3876087a9b497b487b4a5b475b476a491a4a894ba74a174b083804354714071704185ba74ba86a964a993b843b876a8b387a9b4a8b487b4a5b475b4ba745471 box30343_15_gram16_run0_eq (box30343_15_gram16_run32_eq)

def box30343_15_gram16 : Tree 12 := .close 64 0x431040b943b83197b38790a697b487b4a0b460b491a4b0544053b043904350435062605254714071a05190415041403174ba64a993b843b8b6a865a853b73197b3876087a9b497b487b4a5b475b476a491a4a894ba74a174b083804354714071704185ba74ba86a964a993b843b876a8b387a9b4a8b487b4a5b475b4ba745471
private theorem box30343_15_gram16_checked : box30343_15_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box30343_15_gram16_run (by decide +kernel)

private def box30343_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram15_right.bind (run row30343Orientation.signs 32 0xb074b064b054b09370939053405350439062506260525342547142519041504192314031321065a853b73197608742b621b64296b295a5b495b475b476a495a491a461a4a894b69480738043547140717041403185ba86a964a961a993b843b8b6a876a83197b38792a6a9b4a8b497b487b4a5b475b4b1a491a4ba74a1745471))).map Grid.toRows)
private def box30343_15_gram17_run0 : Option (Grid 12) := box30343_15_gram17_run0Rows.map Grid.ofRows
private theorem box30343_15_gram17_run0_eq : (box30343_15_gram15_right.bind (run row30343Orientation.signs 32 0xb074b064b054b09370939053405350439062506260525342547142519041504192314031321065a853b73197608742b621b64296b295a5b495b475b476a495a491a461a4a894b69480738043547140717041403185ba86a964a961a993b843b8b6a876a83197b38792a6a9b4a8b497b487b4a5b475b4b1a491a4ba74a1745471)) = box30343_15_gram17_run0 := by decide +kernel

private def box30343_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram17_run0.bind (run row30343Orientation.signs 32 0xb074b064b054b09370939053405350439062506260525342547142519041504192314031321065a853b73197608742b621b64296b295a5b495b475b476a495a4))).map Grid.toRows)
private def box30343_15_gram17_run32 : Option (Grid 12) := box30343_15_gram17_run32Rows.map Grid.ofRows
private theorem box30343_15_gram17_run32_eq : (box30343_15_gram17_run0.bind (run row30343Orientation.signs 32 0xb074b064b054b09370939053405350439062506260525342547142519041504192314031321065a853b73197608742b621b64296b295a5b495b475b476a495a4)) = box30343_15_gram17_run32 := by decide +kernel

private theorem box30343_15_gram17_run : box30343_15_gram15_right.bind (run row30343Orientation.signs 64 0xb074b064b054b09370939053405350439062506260525342547142519041504192314031321065a853b73197608742b621b64296b295a5b495b475b476a495a491a461a4a894b69480738043547140717041403185ba86a964a961a993b843b8b6a876a83197b38792a6a9b4a8b497b487b4a5b475b4b1a491a4ba74a1745471) = box30343_15_gram17_run32 :=
  run_from_eq row30343Orientation.signs 32 32 0xb074b064b054b09370939053405350439062506260525342547142519041504192314031321065a853b73197608742b621b64296b295a5b495b475b476a495a491a461a4a894b69480738043547140717041403185ba86a964a961a993b843b8b6a876a83197b38792a6a9b4a8b497b487b4a5b475b4b1a491a4ba74a1745471 box30343_15_gram17_run0_eq (box30343_15_gram17_run32_eq)

def box30343_15_gram17 : Tree 12 := .close 64 0xb074b064b054b09370939053405350439062506260525342547142519041504192314031321065a853b73197608742b621b64296b295a5b495b475b476a495a491a461a4a894b69480738043547140717041403185ba86a964a961a993b843b8b6a876a83197b38792a6a9b4a8b497b487b4a5b475b4b1a491a4ba74a1745471
private theorem box30343_15_gram17_checked : box30343_15_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram17_run (by decide +kernel)

def box30343_15_gram15 : Tree 12 := .split 30 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b454714071704174ba75b4a894ba74547174baa9b475b4ba74547174baba74 4 7 (-86103531408041) box30343_15_gram16 box30343_15_gram17
private theorem box30343_15_gram15_checked : box30343_15_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram15_run box30343_15_gram15_left_eq box30343_15_gram15_right_eq box30343_15_gram16_checked box30343_15_gram17_checked

private def box30343_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram14_right.bind (run row30343Orientation.signs 10 0x91845471b04174ba81b4b1a481a4a894ba74a174))).map Grid.toRows)
private def box30343_15_gram18_run0 : Option (Grid 12) := box30343_15_gram18_run0Rows.map Grid.ofRows
private theorem box30343_15_gram18_run0_eq : (box30343_15_gram14_right.bind (run row30343Orientation.signs 10 0x91845471b04174ba81b4b1a481a4a894ba74a174)) = box30343_15_gram18_run0 := by decide +kernel

private theorem box30343_15_gram18_run : box30343_15_gram14_right.bind (run row30343Orientation.signs 10 0x91845471b04174ba81b4b1a481a4a894ba74a174) = box30343_15_gram18_run0 :=
  box30343_15_gram18_run0_eq

private def box30343_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram18_run0 0 0 4 7 (-86103531408041) false).map Grid.toRows)
private def box30343_15_gram18_left : Option (Grid 12) := box30343_15_gram18_leftRows.map Grid.ofRows
private theorem box30343_15_gram18_left_eq : splitChild? row30343Orientation.signs box30343_15_gram18_run0 0 0 4 7 (-86103531408041) false = box30343_15_gram18_left := by decide +kernel

private def box30343_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram18_run0 0 0 4 7 (-86103531408041) true).map Grid.toRows)
private def box30343_15_gram18_right : Option (Grid 12) := box30343_15_gram18_rightRows.map Grid.ofRows
private theorem box30343_15_gram18_right_eq : splitChild? row30343Orientation.signs box30343_15_gram18_run0 0 0 4 7 (-86103531408041) true = box30343_15_gram18_right := by decide +kernel

private def box30343_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram18_left.bind (run row30343Orientation.signs 32 0x931093b83197b38790a6a096a9b497b487b460b4b6949184ba74b0436052a0b150419031403174ba64a993b843b865a83197b387a9b497b487b4a5b481b4a8949184ba74b174a174b04354b1a05190415041403185ba74ba86a993b843b83197a587b387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174))).map Grid.toRows)
private def box30343_15_gram19_run0 : Option (Grid 12) := box30343_15_gram19_run0Rows.map Grid.ofRows
private theorem box30343_15_gram19_run0_eq : (box30343_15_gram18_left.bind (run row30343Orientation.signs 32 0x931093b83197b38790a6a096a9b497b487b460b4b6949184ba74b0436052a0b150419031403174ba64a993b843b865a83197b387a9b497b487b4a5b481b4a8949184ba74b174a174b04354b1a05190415041403185ba74ba86a993b843b83197a587b387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174)) = box30343_15_gram19_run0 := by decide +kernel

private def box30343_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram19_run0.bind (run row30343Orientation.signs 28 0x931093b83197b38790a6a096a9b497b487b460b4b6949184ba74b0436052a0b150419031403174ba64a993b843b865a83197b387a9b497b4))).map Grid.toRows)
private def box30343_15_gram19_run32 : Option (Grid 12) := box30343_15_gram19_run32Rows.map Grid.ofRows
private theorem box30343_15_gram19_run32_eq : (box30343_15_gram19_run0.bind (run row30343Orientation.signs 28 0x931093b83197b38790a6a096a9b497b487b460b4b6949184ba74b0436052a0b150419031403174ba64a993b843b865a83197b387a9b497b4)) = box30343_15_gram19_run32 := by decide +kernel

private theorem box30343_15_gram19_run : box30343_15_gram18_left.bind (run row30343Orientation.signs 60 0x931093b83197b38790a6a096a9b497b487b460b4b6949184ba74b0436052a0b150419031403174ba64a993b843b865a83197b387a9b497b487b4a5b481b4a8949184ba74b174a174b04354b1a05190415041403185ba74ba86a993b843b83197a587b387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174) = box30343_15_gram19_run32 :=
  run_from_eq row30343Orientation.signs 32 28 0x931093b83197b38790a6a096a9b497b487b460b4b6949184ba74b0436052a0b150419031403174ba64a993b843b865a83197b387a9b497b487b4a5b481b4a8949184ba74b174a174b04354b1a05190415041403185ba74ba86a993b843b83197a587b387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174 box30343_15_gram19_run0_eq (box30343_15_gram19_run32_eq)

def box30343_15_gram19 : Tree 12 := .close 60 0x931093b83197b38790a6a096a9b497b487b460b4b6949184ba74b0436052a0b150419031403174ba64a993b843b865a83197b387a9b497b487b4a5b481b4a8949184ba74b174a174b04354b1a05190415041403185ba74ba86a993b843b83197a587b387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174
private theorem box30343_15_gram19_checked : box30343_15_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box30343_15_gram19_run (by decide +kernel)

private def box30343_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram18_right.bind (run row30343Orientation.signs 32 0x91a0913090a6a09660b46052a0b1903165a83197a5b491a4a894b694b04350435471a05190415041403185ba86a964a993b843b853b731b73197b3879387a9b497b487b4a5b475b4ba74b174a1745471))).map Grid.toRows)
private def box30343_15_gram20_run0 : Option (Grid 12) := box30343_15_gram20_run0Rows.map Grid.ofRows
private theorem box30343_15_gram20_run0_eq : (box30343_15_gram18_right.bind (run row30343Orientation.signs 32 0x91a0913090a6a09660b46052a0b1903165a83197a5b491a4a894b694b04350435471a05190415041403185ba86a964a993b843b853b731b73197b3879387a9b497b487b4a5b475b4ba74b174a1745471)) = box30343_15_gram20_run0 := by decide +kernel

private def box30343_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram20_run0.bind (run row30343Orientation.signs 8 0x91a0913090a6a09660b46052a0b19031))).map Grid.toRows)
private def box30343_15_gram20_run32 : Option (Grid 12) := box30343_15_gram20_run32Rows.map Grid.ofRows
private theorem box30343_15_gram20_run32_eq : (box30343_15_gram20_run0.bind (run row30343Orientation.signs 8 0x91a0913090a6a09660b46052a0b19031)) = box30343_15_gram20_run32 := by decide +kernel

private theorem box30343_15_gram20_run : box30343_15_gram18_right.bind (run row30343Orientation.signs 40 0x91a0913090a6a09660b46052a0b1903165a83197a5b491a4a894b694b04350435471a05190415041403185ba86a964a993b843b853b731b73197b3879387a9b497b487b4a5b475b4ba74b174a1745471) = box30343_15_gram20_run32 :=
  run_from_eq row30343Orientation.signs 32 8 0x91a0913090a6a09660b46052a0b1903165a83197a5b491a4a894b694b04350435471a05190415041403185ba86a964a993b843b853b731b73197b3879387a9b497b487b4a5b475b4ba74b174a1745471 box30343_15_gram20_run0_eq (box30343_15_gram20_run32_eq)

def box30343_15_gram20 : Tree 12 := .close 40 0x91a0913090a6a09660b46052a0b1903165a83197a5b491a4a894b694b04350435471a05190415041403185ba86a964a993b843b853b731b73197b3879387a9b497b487b4a5b475b4ba74b174a1745471
private theorem box30343_15_gram20_checked : box30343_15_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram20_run (by decide +kernel)

def box30343_15_gram18 : Tree 12 := .split 10 0x91845471b04174ba81b4b1a481a4a894ba74a174 4 7 (-86103531408041) box30343_15_gram19 box30343_15_gram20
private theorem box30343_15_gram18_checked : box30343_15_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box30343_15_gram18_run box30343_15_gram18_left_eq box30343_15_gram18_right_eq box30343_15_gram19_checked box30343_15_gram20_checked

def box30343_15_gram14 : Tree 12 := .split 11 0x74ba7694ba7474ba64a9a9b4ba7474baba7474baba74 1 7 (-114400829876002) box30343_15_gram15 box30343_15_gram18
private theorem box30343_15_gram14_checked : box30343_15_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram14_run box30343_15_gram14_left_eq box30343_15_gram14_right_eq box30343_15_gram15_checked box30343_15_gram18_checked

private def box30343_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram13_right.bind (run row30343Orientation.signs 3 0xb38787b48794))).map Grid.toRows)
private def box30343_15_gram21_run0 : Option (Grid 12) := box30343_15_gram21_run0Rows.map Grid.ofRows
private theorem box30343_15_gram21_run0_eq : (box30343_15_gram13_right.bind (run row30343Orientation.signs 3 0xb38787b48794)) = box30343_15_gram21_run0 := by decide +kernel

private theorem box30343_15_gram21_run : box30343_15_gram13_right.bind (run row30343Orientation.signs 3 0xb38787b48794) = box30343_15_gram21_run0 :=
  box30343_15_gram21_run0_eq

private def box30343_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram21_run0 0 0 1 7 (-114400829876002) false).map Grid.toRows)
private def box30343_15_gram21_left : Option (Grid 12) := box30343_15_gram21_leftRows.map Grid.ofRows
private theorem box30343_15_gram21_left_eq : splitChild? row30343Orientation.signs box30343_15_gram21_run0 0 0 1 7 (-114400829876002) false = box30343_15_gram21_left := by decide +kernel

private def box30343_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram21_run0 0 0 1 7 (-114400829876002) true).map Grid.toRows)
private def box30343_15_gram21_right : Option (Grid 12) := box30343_15_gram21_rightRows.map Grid.ofRows
private theorem box30343_15_gram21_right_eq : splitChild? row30343Orientation.signs box30343_15_gram21_run0 0 0 1 7 (-114400829876002) true = box30343_15_gram21_right := by decide +kernel

private def box30343_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram21_left.bind (run row30343Orientation.signs 22 0x81b975b491b4b1545471754175b4547175b45471754175b45471754175b4547175b45471754175b45471b174))).map Grid.toRows)
private def box30343_15_gram22_run0 : Option (Grid 12) := box30343_15_gram22_run0Rows.map Grid.ofRows
private theorem box30343_15_gram22_run0_eq : (box30343_15_gram21_left.bind (run row30343Orientation.signs 22 0x81b975b491b4b1545471754175b4547175b45471754175b45471754175b4547175b45471754175b45471b174)) = box30343_15_gram22_run0 := by decide +kernel

private theorem box30343_15_gram22_run : box30343_15_gram21_left.bind (run row30343Orientation.signs 22 0x81b975b491b4b1545471754175b4547175b45471754175b45471754175b4547175b45471754175b45471b174) = box30343_15_gram22_run0 :=
  box30343_15_gram22_run0_eq

private def box30343_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram22_run0 0 0 4 7 (-51625731320504) false).map Grid.toRows)
private def box30343_15_gram22_left : Option (Grid 12) := box30343_15_gram22_leftRows.map Grid.ofRows
private theorem box30343_15_gram22_left_eq : splitChild? row30343Orientation.signs box30343_15_gram22_run0 0 0 4 7 (-51625731320504) false = box30343_15_gram22_left := by decide +kernel

private def box30343_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram22_run0 0 0 4 7 (-51625731320504) true).map Grid.toRows)
private def box30343_15_gram22_right : Option (Grid 12) := box30343_15_gram22_rightRows.map Grid.ofRows
private theorem box30343_15_gram22_right_eq : splitChild? row30343Orientation.signs box30343_15_gram22_run0 0 0 4 7 (-51625731320504) true = box30343_15_gram22_right := by decide +kernel

private def box30343_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram22_left.bind (run row30343Orientation.signs 32 0x8053506260915341903131906180613093108097908790a6708360526391a0818061a0419041613065a86052639140815087a5b485b475b4a1b481b4b154708354718031403161a965a861a831b753973197a5b495b485b475b4a1b481b491a461a4a894b1548073547193b843b853b781b7b387a9b497b487b475b4ba74b174a1745471))).map Grid.toRows)
private def box30343_15_gram23_run0 : Option (Grid 12) := box30343_15_gram23_run0Rows.map Grid.ofRows
private theorem box30343_15_gram23_run0_eq : (box30343_15_gram22_left.bind (run row30343Orientation.signs 32 0x8053506260915341903131906180613093108097908790a6708360526391a0818061a0419041613065a86052639140815087a5b485b475b4a1b481b4b154708354718031403161a965a861a831b753973197a5b495b485b475b4a1b481b491a461a4a894b1548073547193b843b853b781b7b387a9b497b487b475b4ba74b174a1745471)) = box30343_15_gram23_run0 := by decide +kernel

private def box30343_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram23_run0.bind (run row30343Orientation.signs 32 0x8053506260915341903131906180613093108097908790a6708360526391a0818061a0419041613065a86052639140815087a5b485b475b4a1b481b4b154708354718031))).map Grid.toRows)
private def box30343_15_gram23_run32 : Option (Grid 12) := box30343_15_gram23_run32Rows.map Grid.ofRows
private theorem box30343_15_gram23_run32_eq : (box30343_15_gram23_run0.bind (run row30343Orientation.signs 32 0x8053506260915341903131906180613093108097908790a6708360526391a0818061a0419041613065a86052639140815087a5b485b475b4a1b481b4b154708354718031)) = box30343_15_gram23_run32 := by decide +kernel

private def box30343_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram23_run32.bind (run row30343Orientation.signs 2 0x80535062))).map Grid.toRows)
private def box30343_15_gram23_run64 : Option (Grid 12) := box30343_15_gram23_run64Rows.map Grid.ofRows
private theorem box30343_15_gram23_run64_eq : (box30343_15_gram23_run32.bind (run row30343Orientation.signs 2 0x80535062)) = box30343_15_gram23_run64 := by decide +kernel

private theorem box30343_15_gram23_run : box30343_15_gram22_left.bind (run row30343Orientation.signs 66 0x8053506260915341903131906180613093108097908790a6708360526391a0818061a0419041613065a86052639140815087a5b485b475b4a1b481b4b154708354718031403161a965a861a831b753973197a5b495b485b475b4a1b481b491a461a4a894b1548073547193b843b853b781b7b387a9b497b487b475b4ba74b174a1745471) = box30343_15_gram23_run64 :=
  run_from_eq row30343Orientation.signs 32 34 0x8053506260915341903131906180613093108097908790a6708360526391a0818061a0419041613065a86052639140815087a5b485b475b4a1b481b4b154708354718031403161a965a861a831b753973197a5b495b485b475b4a1b481b491a461a4a894b1548073547193b843b853b781b7b387a9b497b487b475b4ba74b174a1745471 box30343_15_gram23_run0_eq (run_from_eq row30343Orientation.signs 32 2 0x8053506260915341903131906180613093108097908790a6708360526391a0818061a0419041613065a86052639140815087a5b485b475b4a1b481b4b154708354718031 box30343_15_gram23_run32_eq (box30343_15_gram23_run64_eq))

def box30343_15_gram23 : Tree 12 := .close 66 0x8053506260915341903131906180613093108097908790a6708360526391a0818061a0419041613065a86052639140815087a5b485b475b4a1b481b4b154708354718031403161a965a861a831b753973197a5b495b485b475b4a1b481b491a461a4a894b1548073547193b843b853b781b7b387a9b497b487b475b4ba74b174a1745471
private theorem box30343_15_gram23_checked : box30343_15_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box30343_15_gram23_run (by decide +kernel)

private def box30343_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram22_right.bind (run row30343Orientation.signs 32 0x6052608180315031531065a861a853b731b73197b3875087a8b497b487b4a5b485b475b4a1b491b481b471b4ba74b174a174b154807354717451a54175417041403193b843b831b7b3973197b38797b487b475b491b471b4b174a174b15454717541))).map Grid.toRows)
private def box30343_15_gram24_run0 : Option (Grid 12) := box30343_15_gram24_run0Rows.map Grid.ofRows
private theorem box30343_15_gram24_run0_eq : (box30343_15_gram22_right.bind (run row30343Orientation.signs 32 0x6052608180315031531065a861a853b731b73197b3875087a8b497b487b4a5b485b475b4a1b491b481b471b4ba74b174a174b154807354717451a54175417041403193b843b831b7b3973197b38797b487b475b491b471b4b174a174b15454717541)) = box30343_15_gram24_run0 := by decide +kernel

private def box30343_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram24_run0.bind (run row30343Orientation.signs 17 0x6052608180315031531065a861a853b731b73197b3875087a8b497b487b4a5b485b4))).map Grid.toRows)
private def box30343_15_gram24_run32 : Option (Grid 12) := box30343_15_gram24_run32Rows.map Grid.ofRows
private theorem box30343_15_gram24_run32_eq : (box30343_15_gram24_run0.bind (run row30343Orientation.signs 17 0x6052608180315031531065a861a853b731b73197b3875087a8b497b487b4a5b485b4)) = box30343_15_gram24_run32 := by decide +kernel

private theorem box30343_15_gram24_run : box30343_15_gram22_right.bind (run row30343Orientation.signs 49 0x6052608180315031531065a861a853b731b73197b3875087a8b497b487b4a5b485b475b4a1b491b481b471b4ba74b174a174b154807354717451a54175417041403193b843b831b7b3973197b38797b487b475b491b471b4b174a174b15454717541) = box30343_15_gram24_run32 :=
  run_from_eq row30343Orientation.signs 32 17 0x6052608180315031531065a861a853b731b73197b3875087a8b497b487b4a5b485b475b4a1b491b481b471b4ba74b174a174b154807354717451a54175417041403193b843b831b7b3973197b38797b487b475b491b471b4b174a174b15454717541 box30343_15_gram24_run0_eq (box30343_15_gram24_run32_eq)

def box30343_15_gram24 : Tree 12 := .close 49 0x6052608180315031531065a861a853b731b73197b3875087a8b497b487b4a5b485b475b4a1b491b481b471b4ba74b174a174b154807354717451a54175417041403193b843b831b7b3973197b38797b487b475b491b471b4b174a174b15454717541
private theorem box30343_15_gram24_checked : box30343_15_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram24_run (by decide +kernel)

def box30343_15_gram22 : Tree 12 := .split 22 0x81b975b491b4b1545471754175b4547175b45471754175b45471754175b4547175b45471754175b45471b174 4 7 (-51625731320504) box30343_15_gram23 box30343_15_gram24
private theorem box30343_15_gram22_checked : box30343_15_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram22_run box30343_15_gram22_left_eq box30343_15_gram22_right_eq box30343_15_gram23_checked box30343_15_gram24_checked

private def box30343_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram21_right.bind (run row30343Orientation.signs 16 0x81b7b154547175b4547175b4547175b49584547175b4547153b775b4b1745471))).map Grid.toRows)
private def box30343_15_gram25_run0 : Option (Grid 12) := box30343_15_gram25_run0Rows.map Grid.ofRows
private theorem box30343_15_gram25_run0_eq : (box30343_15_gram21_right.bind (run row30343Orientation.signs 16 0x81b7b154547175b4547175b4547175b49584547175b4547153b775b4b1745471)) = box30343_15_gram25_run0 := by decide +kernel

private theorem box30343_15_gram25_run : box30343_15_gram21_right.bind (run row30343Orientation.signs 16 0x81b7b154547175b4547175b4547175b49584547175b4547153b775b4b1745471) = box30343_15_gram25_run0 :=
  box30343_15_gram25_run0_eq

private def box30343_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram25_run0 0 0 4 7 (-51625731320504) false).map Grid.toRows)
private def box30343_15_gram25_left : Option (Grid 12) := box30343_15_gram25_leftRows.map Grid.ofRows
private theorem box30343_15_gram25_left_eq : splitChild? row30343Orientation.signs box30343_15_gram25_run0 0 0 4 7 (-51625731320504) false = box30343_15_gram25_left := by decide +kernel

private def box30343_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram25_run0 0 0 4 7 (-51625731320504) true).map Grid.toRows)
private def box30343_15_gram25_right : Option (Grid 12) := box30343_15_gram25_rightRows.map Grid.ofRows
private theorem box30343_15_gram25_right_eq : splitChild? row30343Orientation.signs box30343_15_gram25_run0 0 0 4 7 (-51625731320504) true = box30343_15_gram25_right := by decide +kernel

private def box30343_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram25_left.bind (run row30343Orientation.signs 30 0x931090a66052a0b1a081a04190415041403165a83197a5b485b481b491a4a894b154807393b843b88197b387a9b497b487b4ba74b174a17454717041))).map Grid.toRows)
private def box30343_15_gram26_run0 : Option (Grid 12) := box30343_15_gram26_run0Rows.map Grid.ofRows
private theorem box30343_15_gram26_run0_eq : (box30343_15_gram25_left.bind (run row30343Orientation.signs 30 0x931090a66052a0b1a081a04190415041403165a83197a5b485b481b491a4a894b154807393b843b88197b387a9b497b487b4ba74b174a17454717041)) = box30343_15_gram26_run0 := by decide +kernel

private theorem box30343_15_gram26_run : box30343_15_gram25_left.bind (run row30343Orientation.signs 30 0x931090a66052a0b1a081a04190415041403165a83197a5b485b481b491a4a894b154807393b843b88197b387a9b497b487b4ba74b174a17454717041) = box30343_15_gram26_run0 :=
  box30343_15_gram26_run0_eq

def box30343_15_gram26 : Tree 12 := .close 30 0x931090a66052a0b1a081a04190415041403165a83197a5b485b481b491a4a894b154807393b843b88197b387a9b497b487b4ba74b174a17454717041
private theorem box30343_15_gram26_checked : box30343_15_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box30343_15_gram26_run (by decide +kernel)

private def box30343_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram25_right.bind (run row30343Orientation.signs 32 0x80a6a085a5b485b4a8548073a582506260525471705182a0652065a860a850a8a286a086a5b485b475b480b4a85475838073a5826052a0814081547170515310821065a83197a28682b521b5b295a5b495b485b475b481b480b4b15475838073b04350434081547180714071b0517051a04121305310821093b8319721b5b295329595b485b475b481b49184b354b154758380735471807170512130531053973197329595b485b475b481b49184b154504340815471531053973197508795b485b475b481b49184b154807354717041403193b843b8b3973197b387a8b497b487b475b491b481b4ba74b174a174b1545471))).map Grid.toRows)
private def box30343_15_gram27_run0 : Option (Grid 12) := box30343_15_gram27_run0Rows.map Grid.ofRows
private theorem box30343_15_gram27_run0_eq : (box30343_15_gram25_right.bind (run row30343Orientation.signs 32 0x80a6a085a5b485b4a8548073a582506260525471705182a0652065a860a850a8a286a086a5b485b475b480b4a85475838073a5826052a0814081547170515310821065a83197a28682b521b5b295a5b495b485b475b481b480b4b15475838073b04350434081547180714071b0517051a04121305310821093b8319721b5b295329595b485b475b481b49184b354b154758380735471807170512130531053973197329595b485b475b481b49184b154504340815471531053973197508795b485b475b481b49184b154807354717041403193b843b8b3973197b387a8b497b487b475b491b481b4ba74b174a174b1545471)) = box30343_15_gram27_run0 := by decide +kernel

private def box30343_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram27_run0.bind (run row30343Orientation.signs 32 0x80a6a085a5b485b4a8548073a582506260525471705182a0652065a860a850a8a286a086a5b485b475b480b4a85475838073a5826052a0814081547170515310821065a83197a28682b521b5b295a5b495b485b475b481b480b4b15475838073b04350434081547180714071b0517051a04121305310821093b8319721b5b295329595b485b475b481b49184b354b154758380735471807170512130531053973197329595b485b475b481b49184b1545043))).map Grid.toRows)
private def box30343_15_gram27_run32 : Option (Grid 12) := box30343_15_gram27_run32Rows.map Grid.ofRows
private theorem box30343_15_gram27_run32_eq : (box30343_15_gram27_run0.bind (run row30343Orientation.signs 32 0x80a6a085a5b485b4a8548073a582506260525471705182a0652065a860a850a8a286a086a5b485b475b480b4a85475838073a5826052a0814081547170515310821065a83197a28682b521b5b295a5b495b485b475b481b480b4b15475838073b04350434081547180714071b0517051a04121305310821093b8319721b5b295329595b485b475b481b49184b354b154758380735471807170512130531053973197329595b485b475b481b49184b1545043)) = box30343_15_gram27_run32 := by decide +kernel

private def box30343_15_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram27_run32.bind (run row30343Orientation.signs 32 0x80a6a085a5b485b4a8548073a582506260525471705182a0652065a860a850a8a286a086a5b485b475b480b4a85475838073a5826052a0814081547170515310821065a83197a28682b521b5b295a5b495b485b475b481b480b4b15475838073b04350434081547180714071b0517051a041))).map Grid.toRows)
private def box30343_15_gram27_run64 : Option (Grid 12) := box30343_15_gram27_run64Rows.map Grid.ofRows
private theorem box30343_15_gram27_run64_eq : (box30343_15_gram27_run32.bind (run row30343Orientation.signs 32 0x80a6a085a5b485b4a8548073a582506260525471705182a0652065a860a850a8a286a086a5b485b475b480b4a85475838073a5826052a0814081547170515310821065a83197a28682b521b5b295a5b495b485b475b481b480b4b15475838073b04350434081547180714071b0517051a041)) = box30343_15_gram27_run64 := by decide +kernel

private def box30343_15_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram27_run64.bind (run row30343Orientation.signs 25 0x80a6a085a5b485b4a8548073a582506260525471705182a0652065a860a850a8a286a086a5b485b475b480b4a85475838073))).map Grid.toRows)
private def box30343_15_gram27_run96 : Option (Grid 12) := box30343_15_gram27_run96Rows.map Grid.ofRows
private theorem box30343_15_gram27_run96_eq : (box30343_15_gram27_run64.bind (run row30343Orientation.signs 25 0x80a6a085a5b485b4a8548073a582506260525471705182a0652065a860a850a8a286a086a5b485b475b480b4a85475838073)) = box30343_15_gram27_run96 := by decide +kernel

private theorem box30343_15_gram27_run : box30343_15_gram25_right.bind (run row30343Orientation.signs 121 0x80a6a085a5b485b4a8548073a582506260525471705182a0652065a860a850a8a286a086a5b485b475b480b4a85475838073a5826052a0814081547170515310821065a83197a28682b521b5b295a5b495b485b475b481b480b4b15475838073b04350434081547180714071b0517051a04121305310821093b8319721b5b295329595b485b475b481b49184b354b154758380735471807170512130531053973197329595b485b475b481b49184b154504340815471531053973197508795b485b475b481b49184b154807354717041403193b843b8b3973197b387a8b497b487b475b491b481b4ba74b174a174b1545471) = box30343_15_gram27_run96 :=
  run_from_eq row30343Orientation.signs 32 89 0x80a6a085a5b485b4a8548073a582506260525471705182a0652065a860a850a8a286a086a5b485b475b480b4a85475838073a5826052a0814081547170515310821065a83197a28682b521b5b295a5b495b485b475b481b480b4b15475838073b04350434081547180714071b0517051a04121305310821093b8319721b5b295329595b485b475b481b49184b354b154758380735471807170512130531053973197329595b485b475b481b49184b154504340815471531053973197508795b485b475b481b49184b154807354717041403193b843b8b3973197b387a8b497b487b475b491b481b4ba74b174a174b1545471 box30343_15_gram27_run0_eq (run_from_eq row30343Orientation.signs 32 57 0x80a6a085a5b485b4a8548073a582506260525471705182a0652065a860a850a8a286a086a5b485b475b480b4a85475838073a5826052a0814081547170515310821065a83197a28682b521b5b295a5b495b485b475b481b480b4b15475838073b04350434081547180714071b0517051a04121305310821093b8319721b5b295329595b485b475b481b49184b354b154758380735471807170512130531053973197329595b485b475b481b49184b1545043 box30343_15_gram27_run32_eq (run_from_eq row30343Orientation.signs 32 25 0x80a6a085a5b485b4a8548073a582506260525471705182a0652065a860a850a8a286a086a5b485b475b480b4a85475838073a5826052a0814081547170515310821065a83197a28682b521b5b295a5b495b485b475b481b480b4b15475838073b04350434081547180714071b0517051a041 box30343_15_gram27_run64_eq (box30343_15_gram27_run96_eq)))

def box30343_15_gram27 : Tree 12 := .close 121 0x80a6a085a5b485b4a8548073a582506260525471705182a0652065a860a850a8a286a086a5b485b475b480b4a85475838073a5826052a0814081547170515310821065a83197a28682b521b5b295a5b495b485b475b481b480b4b15475838073b04350434081547180714071b0517051a04121305310821093b8319721b5b295329595b485b475b481b49184b354b154758380735471807170512130531053973197329595b485b475b481b49184b154504340815471531053973197508795b485b475b481b49184b154807354717041403193b843b8b3973197b387a8b497b487b475b491b481b4ba74b174a174b1545471
private theorem box30343_15_gram27_checked : box30343_15_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram27_run (by decide +kernel)

def box30343_15_gram25 : Tree 12 := .split 16 0x81b7b154547175b4547175b4547175b49584547175b4547153b775b4b1745471 4 7 (-51625731320504) box30343_15_gram26 box30343_15_gram27
private theorem box30343_15_gram25_checked : box30343_15_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box30343_15_gram25_run box30343_15_gram25_left_eq box30343_15_gram25_right_eq box30343_15_gram26_checked box30343_15_gram27_checked

def box30343_15_gram21 : Tree 12 := .split 3 0xb38787b48794 1 7 (-114400829876002) box30343_15_gram22 box30343_15_gram25
private theorem box30343_15_gram21_checked : box30343_15_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box30343_15_gram21_run box30343_15_gram21_left_eq box30343_15_gram21_right_eq box30343_15_gram22_checked box30343_15_gram25_checked

def box30343_15_gram13 : Tree 12 := .split 0 0x0 4 7 (-73375090687405) box30343_15_gram14 box30343_15_gram21
theorem box30343_15_gram13_checked : box30343_15_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_15_gram13_run box30343_15_gram13_left_eq box30343_15_gram13_right_eq box30343_15_gram14_checked box30343_15_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

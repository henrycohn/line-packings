module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box07.Bounds

/-! # Gram checks for row 30343 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_7_gram1_run : box30343_7_gram0_left.bind (run row30343Orientation.signs 0 0x0) = box30343_7_gram0_left :=
  run_from_zero row30343Orientation.signs 0 box30343_7_gram0_left

private def box30343_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram0_left 0 0 1 7 (-135451276010538) false).map Grid.toRows)
private def box30343_7_gram1_left : Option (Grid 12) := box30343_7_gram1_leftRows.map Grid.ofRows
private theorem box30343_7_gram1_left_eq : splitChild? row30343Orientation.signs box30343_7_gram0_left 0 0 1 7 (-135451276010538) false = box30343_7_gram1_left := by decide +kernel

private def box30343_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram0_left 0 0 1 7 (-135451276010538) true).map Grid.toRows)
private def box30343_7_gram1_right : Option (Grid 12) := box30343_7_gram1_rightRows.map Grid.ofRows
private theorem box30343_7_gram1_right_eq : splitChild? row30343Orientation.signs box30343_7_gram0_left 0 0 1 7 (-135451276010538) true = box30343_7_gram1_right := by decide +kernel

private theorem box30343_7_gram2_run : box30343_7_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_7_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_7_gram1_left

private def box30343_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram1_left 0 0 4 7 (-71278144098616) false).map Grid.toRows)
private def box30343_7_gram2_left : Option (Grid 12) := box30343_7_gram2_leftRows.map Grid.ofRows
private theorem box30343_7_gram2_left_eq : splitChild? row30343Orientation.signs box30343_7_gram1_left 0 0 4 7 (-71278144098616) false = box30343_7_gram2_left := by decide +kernel

private def box30343_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram1_left 0 0 4 7 (-71278144098616) true).map Grid.toRows)
private def box30343_7_gram2_right : Option (Grid 12) := box30343_7_gram2_rightRows.map Grid.ofRows
private theorem box30343_7_gram2_right_eq : splitChild? row30343Orientation.signs box30343_7_gram1_left 0 0 4 7 (-71278144098616) true = box30343_7_gram2_right := by decide +kernel

private def box30343_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram2_left.bind (run row30343Orientation.signs 25 0x74ba91a4ba74a174719393b8b387a9b487b476a491a474ba64a8a8948794ba7474ba64a9a9b497b4ba74a17474baa9b8ba74))).map Grid.toRows)
private def box30343_7_gram3_run0 : Option (Grid 12) := box30343_7_gram3_run0Rows.map Grid.ofRows
private theorem box30343_7_gram3_run0_eq : (box30343_7_gram2_left.bind (run row30343Orientation.signs 25 0x74ba91a4ba74a174719393b8b387a9b487b476a491a474ba64a8a8948794ba7474ba64a9a9b497b4ba74a17474baa9b8ba74)) = box30343_7_gram3_run0 := by decide +kernel

private theorem box30343_7_gram3_run : box30343_7_gram2_left.bind (run row30343Orientation.signs 25 0x74ba91a4ba74a174719393b8b387a9b487b476a491a474ba64a8a8948794ba7474ba64a9a9b497b4ba74a17474baa9b8ba74) = box30343_7_gram3_run0 :=
  box30343_7_gram3_run0_eq

private def box30343_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram3_run0 0 0 1 7 (-163071851261646) false).map Grid.toRows)
private def box30343_7_gram3_left : Option (Grid 12) := box30343_7_gram3_leftRows.map Grid.ofRows
private theorem box30343_7_gram3_left_eq : splitChild? row30343Orientation.signs box30343_7_gram3_run0 0 0 1 7 (-163071851261646) false = box30343_7_gram3_left := by decide +kernel

private def box30343_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram3_run0 0 0 1 7 (-163071851261646) true).map Grid.toRows)
private def box30343_7_gram3_right : Option (Grid 12) := box30343_7_gram3_rightRows.map Grid.ofRows
private theorem box30343_7_gram3_right_eq : splitChild? row30343Orientation.signs box30343_7_gram3_run0 0 0 1 7 (-163071851261646) true = box30343_7_gram3_right := by decide +kernel

private def box30343_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram3_left.bind (run row30343Orientation.signs 32 0x91808097908790a680a697b487b481b4b1a491a4ba74b154605254717451a0419041403143b865a8a1b75087a5b485b475b4a1b471b4b1545062b391407175417041543165a853b73197b38787b4a5b475b471b491a4a894b154547175415341543174ba81b943b853b7a1b73197b38797b487b475b4a1b491a4ba74a174b154719354717541))).map Grid.toRows)
private def box30343_7_gram4_run0 : Option (Grid 12) := box30343_7_gram4_run0Rows.map Grid.ofRows
private theorem box30343_7_gram4_run0_eq : (box30343_7_gram3_left.bind (run row30343Orientation.signs 32 0x91808097908790a680a697b487b481b4b1a491a4ba74b154605254717451a0419041403143b865a8a1b75087a5b485b475b4a1b471b4b1545062b391407175417041543165a853b73197b38787b4a5b475b471b491a4a894b154547175415341543174ba81b943b853b7a1b73197b38797b487b475b4a1b491a4ba74a174b154719354717541)) = box30343_7_gram4_run0 := by decide +kernel

private def box30343_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram4_run0.bind (run row30343Orientation.signs 32 0x91808097908790a680a697b487b481b4b1a491a4ba74b154605254717451a0419041403143b865a8a1b75087a5b485b475b4a1b471b4b1545062b391407175417041543165a8))).map Grid.toRows)
private def box30343_7_gram4_run32 : Option (Grid 12) := box30343_7_gram4_run32Rows.map Grid.ofRows
private theorem box30343_7_gram4_run32_eq : (box30343_7_gram4_run0.bind (run row30343Orientation.signs 32 0x91808097908790a680a697b487b481b4b1a491a4ba74b154605254717451a0419041403143b865a8a1b75087a5b485b475b4a1b471b4b1545062b391407175417041543165a8)) = box30343_7_gram4_run32 := by decide +kernel

private def box30343_7_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram4_run32.bind (run row30343Orientation.signs 3 0x918080979087))).map Grid.toRows)
private def box30343_7_gram4_run64 : Option (Grid 12) := box30343_7_gram4_run64Rows.map Grid.ofRows
private theorem box30343_7_gram4_run64_eq : (box30343_7_gram4_run32.bind (run row30343Orientation.signs 3 0x918080979087)) = box30343_7_gram4_run64 := by decide +kernel

private theorem box30343_7_gram4_run : box30343_7_gram3_left.bind (run row30343Orientation.signs 67 0x91808097908790a680a697b487b481b4b1a491a4ba74b154605254717451a0419041403143b865a8a1b75087a5b485b475b4a1b471b4b1545062b391407175417041543165a853b73197b38787b4a5b475b471b491a4a894b154547175415341543174ba81b943b853b7a1b73197b38797b487b475b4a1b491a4ba74a174b154719354717541) = box30343_7_gram4_run64 :=
  run_from_eq row30343Orientation.signs 32 35 0x91808097908790a680a697b487b481b4b1a491a4ba74b154605254717451a0419041403143b865a8a1b75087a5b485b475b4a1b471b4b1545062b391407175417041543165a853b73197b38787b4a5b475b471b491a4a894b154547175415341543174ba81b943b853b7a1b73197b38797b487b475b4a1b491a4ba74a174b154719354717541 box30343_7_gram4_run0_eq (run_from_eq row30343Orientation.signs 32 3 0x91808097908790a680a697b487b481b4b1a491a4ba74b154605254717451a0419041403143b865a8a1b75087a5b485b475b4a1b471b4b1545062b391407175417041543165a8 box30343_7_gram4_run32_eq (box30343_7_gram4_run64_eq))

def box30343_7_gram4 : Tree 12 := .close 67 0x91808097908790a680a697b487b481b4b1a491a4ba74b154605254717451a0419041403143b865a8a1b75087a5b485b475b4a1b471b4b1545062b391407175417041543165a853b73197b38787b4a5b475b471b491a4a894b154547175415341543174ba81b943b853b7a1b73197b38797b487b475b4a1b491a4ba74a174b154719354717541
private theorem box30343_7_gram4_checked : box30343_7_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box30343_7_gram4_run (by decide +kernel)

private def box30343_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram3_right.bind (run row30343Orientation.signs 32 0x821082b992b8b29892a682a680767685a285b2547083658260524251821082ba42ba21ba65a85087a2868076a5b485b4b2547083605254714251821065a8508742b6807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b68076a5b485b475b4b254506260525471425181b964a9b6a865a842b6b295a9b487b4a5b495b475b4a894b694ba74b174b1545471754174ba64a9b6a876a892a642a6a296a9b487b475b4a8949584ba74547175417041))).map Grid.toRows)
private def box30343_7_gram5_run0 : Option (Grid 12) := box30343_7_gram5_run0Rows.map Grid.ofRows
private theorem box30343_7_gram5_run0_eq : (box30343_7_gram3_right.bind (run row30343Orientation.signs 32 0x821082b992b8b29892a682a680767685a285b2547083658260524251821082ba42ba21ba65a85087a2868076a5b485b4b2547083605254714251821065a8508742b6807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b68076a5b485b475b4b254506260525471425181b964a9b6a865a842b6b295a9b487b4a5b495b475b4a894b694ba74b174b1545471754174ba64a9b6a876a892a642a6a296a9b487b475b4a8949584ba74547175417041)) = box30343_7_gram5_run0 := by decide +kernel

private def box30343_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram5_run0.bind (run row30343Orientation.signs 32 0x821082b992b8b29892a682a680767685a285b2547083658260524251821082ba42ba21ba65a85087a2868076a5b485b4b2547083605254714251821065a8508742b6807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b68076a5b485b475b4b254506260525471425181b964a9))).map Grid.toRows)
private def box30343_7_gram5_run32 : Option (Grid 12) := box30343_7_gram5_run32Rows.map Grid.ofRows
private theorem box30343_7_gram5_run32_eq : (box30343_7_gram5_run0.bind (run row30343Orientation.signs 32 0x821082b992b8b29892a682a680767685a285b2547083658260524251821082ba42ba21ba65a85087a2868076a5b485b4b2547083605254714251821065a8508742b6807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b68076a5b485b475b4b254506260525471425181b964a9)) = box30343_7_gram5_run32 := by decide +kernel

private def box30343_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram5_run32.bind (run row30343Orientation.signs 28 0x821082b992b8b29892a682a680767685a285b2547083658260524251821082ba42ba21ba65a85087a2868076a5b485b4b254708360525471))).map Grid.toRows)
private def box30343_7_gram5_run64 : Option (Grid 12) := box30343_7_gram5_run64Rows.map Grid.ofRows
private theorem box30343_7_gram5_run64_eq : (box30343_7_gram5_run32.bind (run row30343Orientation.signs 28 0x821082b992b8b29892a682a680767685a285b2547083658260524251821082ba42ba21ba65a85087a2868076a5b485b4b254708360525471)) = box30343_7_gram5_run64 := by decide +kernel

private theorem box30343_7_gram5_run : box30343_7_gram3_right.bind (run row30343Orientation.signs 92 0x821082b992b8b29892a682a680767685a285b2547083658260524251821082ba42ba21ba65a85087a2868076a5b485b4b2547083605254714251821065a8508742b6807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b68076a5b485b475b4b254506260525471425181b964a9b6a865a842b6b295a9b487b4a5b495b475b4a894b694ba74b174b1545471754174ba64a9b6a876a892a642a6a296a9b487b475b4a8949584ba74547175417041) = box30343_7_gram5_run64 :=
  run_from_eq row30343Orientation.signs 32 60 0x821082b992b8b29892a682a680767685a285b2547083658260524251821082ba42ba21ba65a85087a2868076a5b485b4b2547083605254714251821065a8508742b6807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b68076a5b485b475b4b254506260525471425181b964a9b6a865a842b6b295a9b487b4a5b495b475b4a894b694ba74b174b1545471754174ba64a9b6a876a892a642a6a296a9b487b475b4a8949584ba74547175417041 box30343_7_gram5_run0_eq (run_from_eq row30343Orientation.signs 32 28 0x821082b992b8b29892a682a680767685a285b2547083658260524251821082ba42ba21ba65a85087a2868076a5b485b4b2547083605254714251821065a8508742b6807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b68076a5b485b475b4b254506260525471425181b964a9 box30343_7_gram5_run32_eq (box30343_7_gram5_run64_eq))

def box30343_7_gram5 : Tree 12 := .close 92 0x821082b992b8b29892a682a680767685a285b2547083658260524251821082ba42ba21ba65a85087a2868076a5b485b4b2547083605254714251821065a8508742b6807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b68076a5b485b475b4b254506260525471425181b964a9b6a865a842b6b295a9b487b4a5b495b475b4a894b694ba74b174b1545471754174ba64a9b6a876a892a642a6a296a9b487b475b4a8949584ba74547175417041
private theorem box30343_7_gram5_checked : box30343_7_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box30343_7_gram5_run (by decide +kernel)

def box30343_7_gram3 : Tree 12 := .split 25 0x74ba91a4ba74a174719393b8b387a9b487b476a491a474ba64a8a8948794ba7474ba64a9a9b497b4ba74a17474baa9b8ba74 1 7 (-163071851261646) box30343_7_gram4 box30343_7_gram5
private theorem box30343_7_gram3_checked : box30343_7_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_7_gram3_run box30343_7_gram3_left_eq box30343_7_gram3_right_eq box30343_7_gram4_checked box30343_7_gram5_checked

private def box30343_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram2_right.bind (run row30343Orientation.signs 6 0x75b454b17541b15454b1b174))).map Grid.toRows)
private def box30343_7_gram6_run0 : Option (Grid 12) := box30343_7_gram6_run0Rows.map Grid.ofRows
private theorem box30343_7_gram6_run0_eq : (box30343_7_gram2_right.bind (run row30343Orientation.signs 6 0x75b454b17541b15454b1b174)) = box30343_7_gram6_run0 := by decide +kernel

private theorem box30343_7_gram6_run : box30343_7_gram2_right.bind (run row30343Orientation.signs 6 0x75b454b17541b15454b1b174) = box30343_7_gram6_run0 :=
  box30343_7_gram6_run0_eq

private def box30343_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram6_run0 0 0 1 7 (-164590898788029) false).map Grid.toRows)
private def box30343_7_gram6_left : Option (Grid 12) := box30343_7_gram6_leftRows.map Grid.ofRows
private theorem box30343_7_gram6_left_eq : splitChild? row30343Orientation.signs box30343_7_gram6_run0 0 0 1 7 (-164590898788029) false = box30343_7_gram6_left := by decide +kernel

private def box30343_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram6_run0 0 0 1 7 (-164590898788029) true).map Grid.toRows)
private def box30343_7_gram6_right : Option (Grid 12) := box30343_7_gram6_rightRows.map Grid.ofRows
private theorem box30343_7_gram6_right_eq : splitChild? row30343Orientation.signs box30343_7_gram6_run0 0 0 1 7 (-164590898788029) true = box30343_7_gram6_right := by decide +kernel

private def box30343_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram6_left.bind (run row30343Orientation.signs 5 0x71b4b154547174517541))).map Grid.toRows)
private def box30343_7_gram7_run0 : Option (Grid 12) := box30343_7_gram7_run0Rows.map Grid.ofRows
private theorem box30343_7_gram7_run0_eq : (box30343_7_gram6_left.bind (run row30343Orientation.signs 5 0x71b4b154547174517541)) = box30343_7_gram7_run0 := by decide +kernel

private theorem box30343_7_gram7_run : box30343_7_gram6_left.bind (run row30343Orientation.signs 5 0x71b4b154547174517541) = box30343_7_gram7_run0 :=
  box30343_7_gram7_run0_eq

def box30343_7_gram7 : Tree 12 := .close 5 0x71b4b154547174517541
private theorem box30343_7_gram7_checked : box30343_7_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box30343_7_gram7_run (by decide +kernel)

private def box30343_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram6_right.bind (run row30343Orientation.signs 17 0x534143b854b753b731b7b397b387b17597b487b475b4879454717451754175b45471))).map Grid.toRows)
private def box30343_7_gram8_run0 : Option (Grid 12) := box30343_7_gram8_run0Rows.map Grid.ofRows
private theorem box30343_7_gram8_run0_eq : (box30343_7_gram6_right.bind (run row30343Orientation.signs 17 0x534143b854b753b731b7b397b387b17597b487b475b4879454717451754175b45471)) = box30343_7_gram8_run0 := by decide +kernel

private theorem box30343_7_gram8_run : box30343_7_gram6_right.bind (run row30343Orientation.signs 17 0x534143b854b753b731b7b397b387b17597b487b475b4879454717451754175b45471) = box30343_7_gram8_run0 :=
  box30343_7_gram8_run0_eq

def box30343_7_gram8 : Tree 12 := .close 17 0x534143b854b753b731b7b397b387b17597b487b475b4879454717451754175b45471
private theorem box30343_7_gram8_checked : box30343_7_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box30343_7_gram8_run (by decide +kernel)

def box30343_7_gram6 : Tree 12 := .split 6 0x75b454b17541b15454b1b174 1 7 (-164590898788029) box30343_7_gram7 box30343_7_gram8
private theorem box30343_7_gram6_checked : box30343_7_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30343_7_gram6_run box30343_7_gram6_left_eq box30343_7_gram6_right_eq box30343_7_gram7_checked box30343_7_gram8_checked

def box30343_7_gram2 : Tree 12 := .split 0 0x0 4 7 (-71278144098616) box30343_7_gram3 box30343_7_gram6
private theorem box30343_7_gram2_checked : box30343_7_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_7_gram2_run box30343_7_gram2_left_eq box30343_7_gram2_right_eq box30343_7_gram3_checked box30343_7_gram6_checked

private theorem box30343_7_gram9_run : box30343_7_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_7_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_7_gram1_right

private def box30343_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram1_right 0 0 4 7 (-71278144098616) false).map Grid.toRows)
private def box30343_7_gram9_left : Option (Grid 12) := box30343_7_gram9_leftRows.map Grid.ofRows
private theorem box30343_7_gram9_left_eq : splitChild? row30343Orientation.signs box30343_7_gram1_right 0 0 4 7 (-71278144098616) false = box30343_7_gram9_left := by decide +kernel

private def box30343_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram1_right 0 0 4 7 (-71278144098616) true).map Grid.toRows)
private def box30343_7_gram9_right : Option (Grid 12) := box30343_7_gram9_rightRows.map Grid.ofRows
private theorem box30343_7_gram9_right_eq : splitChild? row30343Orientation.signs box30343_7_gram1_right 0 0 4 7 (-71278144098616) true = box30343_7_gram9_right := by decide +kernel

private def box30343_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram9_left.bind (run row30343Orientation.signs 21 0x74baba7474baba7474baa9b476a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74))).map Grid.toRows)
private def box30343_7_gram10_run0 : Option (Grid 12) := box30343_7_gram10_run0Rows.map Grid.ofRows
private theorem box30343_7_gram10_run0_eq : (box30343_7_gram9_left.bind (run row30343Orientation.signs 21 0x74baba7474baba7474baa9b476a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74)) = box30343_7_gram10_run0 := by decide +kernel

private theorem box30343_7_gram10_run : box30343_7_gram9_left.bind (run row30343Orientation.signs 21 0x74baba7474baba7474baa9b476a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74) = box30343_7_gram10_run0 :=
  box30343_7_gram10_run0_eq

private def box30343_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram10_run0 0 0 1 7 (-106311653233047) false).map Grid.toRows)
private def box30343_7_gram10_left : Option (Grid 12) := box30343_7_gram10_leftRows.map Grid.ofRows
private theorem box30343_7_gram10_left_eq : splitChild? row30343Orientation.signs box30343_7_gram10_run0 0 0 1 7 (-106311653233047) false = box30343_7_gram10_left := by decide +kernel

private def box30343_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram10_run0 0 0 1 7 (-106311653233047) true).map Grid.toRows)
private def box30343_7_gram10_right : Option (Grid 12) := box30343_7_gram10_rightRows.map Grid.ofRows
private theorem box30343_7_gram10_right_eq : splitChild? row30343Orientation.signs box30343_7_gram10_run0 0 0 1 7 (-106311653233047) true = box30343_7_gram10_right := by decide +kernel

private def box30343_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram10_left.bind (run row30343Orientation.signs 32 0x87327241324182314321823021303120321082ba21ba319742b6a29692b472b49184b2543254b1545342547142512130321082b95397319742b621b595b475b481b49184b2543254b15454714251539742b6429672b5b29595b475b481b4b154547175b495a4b694547174ba64a993b843b8b6a864a853b7b38792a6a9b497b487b4a5b475b481a4a894ba74b174a1745471))).map Grid.toRows)
private def box30343_7_gram11_run0 : Option (Grid 12) := box30343_7_gram11_run0Rows.map Grid.ofRows
private theorem box30343_7_gram11_run0_eq : (box30343_7_gram10_left.bind (run row30343Orientation.signs 32 0x87327241324182314321823021303120321082ba21ba319742b6a29692b472b49184b2543254b1545342547142512130321082b95397319742b621b595b475b481b49184b2543254b15454714251539742b6429672b5b29595b475b481b4b154547175b495a4b694547174ba64a993b843b8b6a864a853b7b38792a6a9b497b487b4a5b475b481a4a894ba74b174a1745471)) = box30343_7_gram11_run0 := by decide +kernel

private def box30343_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram11_run0.bind (run row30343Orientation.signs 32 0x87327241324182314321823021303120321082ba21ba319742b6a29692b472b49184b2543254b1545342547142512130321082b95397319742b621b595b475b481b49184b2543254b15454714251539742b6))).map Grid.toRows)
private def box30343_7_gram11_run32 : Option (Grid 12) := box30343_7_gram11_run32Rows.map Grid.ofRows
private theorem box30343_7_gram11_run32_eq : (box30343_7_gram11_run0.bind (run row30343Orientation.signs 32 0x87327241324182314321823021303120321082ba21ba319742b6a29692b472b49184b2543254b1545342547142512130321082b95397319742b621b595b475b481b49184b2543254b15454714251539742b6)) = box30343_7_gram11_run32 := by decide +kernel

private def box30343_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram11_run32.bind (run row30343Orientation.signs 9 0x873272413241823143218230213031203210))).map Grid.toRows)
private def box30343_7_gram11_run64 : Option (Grid 12) := box30343_7_gram11_run64Rows.map Grid.ofRows
private theorem box30343_7_gram11_run64_eq : (box30343_7_gram11_run32.bind (run row30343Orientation.signs 9 0x873272413241823143218230213031203210)) = box30343_7_gram11_run64 := by decide +kernel

private theorem box30343_7_gram11_run : box30343_7_gram10_left.bind (run row30343Orientation.signs 73 0x87327241324182314321823021303120321082ba21ba319742b6a29692b472b49184b2543254b1545342547142512130321082b95397319742b621b595b475b481b49184b2543254b15454714251539742b6429672b5b29595b475b481b4b154547175b495a4b694547174ba64a993b843b8b6a864a853b7b38792a6a9b497b487b4a5b475b481a4a894ba74b174a1745471) = box30343_7_gram11_run64 :=
  run_from_eq row30343Orientation.signs 32 41 0x87327241324182314321823021303120321082ba21ba319742b6a29692b472b49184b2543254b1545342547142512130321082b95397319742b621b595b475b481b49184b2543254b15454714251539742b6429672b5b29595b475b481b4b154547175b495a4b694547174ba64a993b843b8b6a864a853b7b38792a6a9b497b487b4a5b475b481a4a894ba74b174a1745471 box30343_7_gram11_run0_eq (run_from_eq row30343Orientation.signs 32 9 0x87327241324182314321823021303120321082ba21ba319742b6a29692b472b49184b2543254b1545342547142512130321082b95397319742b621b595b475b481b49184b2543254b15454714251539742b6 box30343_7_gram11_run32_eq (box30343_7_gram11_run64_eq))

def box30343_7_gram11 : Tree 12 := .close 73 0x87327241324182314321823021303120321082ba21ba319742b6a29692b472b49184b2543254b1545342547142512130321082b95397319742b621b595b475b481b49184b2543254b15454714251539742b6429672b5b29595b475b481b4b154547175b495a4b694547174ba64a993b843b8b6a864a853b7b38792a6a9b497b487b4a5b475b481a4a894ba74b174a1745471
private theorem box30343_7_gram11_checked : box30343_7_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box30343_7_gram11_run (by decide +kernel)

private def box30343_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram10_right.bind (run row30343Orientation.signs 11 0xa39493b843b8b38787b4918454b181b4b1a481a4a174))).map Grid.toRows)
private def box30343_7_gram12_run0 : Option (Grid 12) := box30343_7_gram12_run0Rows.map Grid.ofRows
private theorem box30343_7_gram12_run0_eq : (box30343_7_gram10_right.bind (run row30343Orientation.signs 11 0xa39493b843b8b38787b4918454b181b4b1a481a4a174)) = box30343_7_gram12_run0 := by decide +kernel

private theorem box30343_7_gram12_run : box30343_7_gram10_right.bind (run row30343Orientation.signs 11 0xa39493b843b8b38787b4918454b181b4b1a481a4a174) = box30343_7_gram12_run0 :=
  box30343_7_gram12_run0_eq

private def box30343_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram12_run0 0 0 4 7 (-87521714999834) false).map Grid.toRows)
private def box30343_7_gram12_left : Option (Grid 12) := box30343_7_gram12_leftRows.map Grid.ofRows
private theorem box30343_7_gram12_left_eq : splitChild? row30343Orientation.signs box30343_7_gram12_run0 0 0 4 7 (-87521714999834) false = box30343_7_gram12_left := by decide +kernel

private def box30343_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram12_run0 0 0 4 7 (-87521714999834) true).map Grid.toRows)
private def box30343_7_gram12_right : Option (Grid 12) := box30343_7_gram12_rightRows.map Grid.ofRows
private theorem box30343_7_gram12_right_eq : splitChild? row30343Orientation.signs box30343_7_gram12_run0 0 0 4 7 (-87521714999834) true = box30343_7_gram12_right := by decide +kernel

private def box30343_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram12_left.bind (run row30343Orientation.signs 32 0x431043b831974097b3877096907697b487b460b4b694b0439043704360527091b04190415041403174ba64a993b843b876a865a831a73197b387a387a9b4a8b497b487b4a5b4ba74a174))).map Grid.toRows)
private def box30343_7_gram13_run0 : Option (Grid 12) := box30343_7_gram13_run0Rows.map Grid.ofRows
private theorem box30343_7_gram13_run0_eq : (box30343_7_gram12_left.bind (run row30343Orientation.signs 32 0x431043b831974097b3877096907697b487b460b4b694b0439043704360527091b04190415041403174ba64a993b843b876a865a831a73197b387a387a9b4a8b497b487b4a5b4ba74a174)) = box30343_7_gram13_run0 := by decide +kernel

private def box30343_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram13_run0.bind (run row30343Orientation.signs 5 0x431043b831974097b387))).map Grid.toRows)
private def box30343_7_gram13_run32 : Option (Grid 12) := box30343_7_gram13_run32Rows.map Grid.ofRows
private theorem box30343_7_gram13_run32_eq : (box30343_7_gram13_run0.bind (run row30343Orientation.signs 5 0x431043b831974097b387)) = box30343_7_gram13_run32 := by decide +kernel

private theorem box30343_7_gram13_run : box30343_7_gram12_left.bind (run row30343Orientation.signs 37 0x431043b831974097b3877096907697b487b460b4b694b0439043704360527091b04190415041403174ba64a993b843b876a865a831a73197b387a387a9b4a8b497b487b4a5b4ba74a174) = box30343_7_gram13_run32 :=
  run_from_eq row30343Orientation.signs 32 5 0x431043b831974097b3877096907697b487b460b4b694b0439043704360527091b04190415041403174ba64a993b843b876a865a831a73197b387a387a9b4a8b497b487b4a5b4ba74a174 box30343_7_gram13_run0_eq (box30343_7_gram13_run32_eq)

def box30343_7_gram13 : Tree 12 := .close 37 0x431043b831974097b3877096907697b487b460b4b694b0439043704360527091b04190415041403174ba64a993b843b876a865a831a73197b387a387a9b4a8b497b487b4a5b4ba74a174
private theorem box30343_7_gram13_checked : box30343_7_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box30343_7_gram13_run (by decide +kernel)

private def box30343_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram12_right.bind (run row30343Orientation.signs 32 0xa0969076a0b4a074607470647093b043904390626052a081b041a041904150418031403164a993b843b876a865a83197b387938792a6a296a9b4a8b497b487b4a5b481b4ba74b174a17491745471))).map Grid.toRows)
private def box30343_7_gram14_run0 : Option (Grid 12) := box30343_7_gram14_run0Rows.map Grid.ofRows
private theorem box30343_7_gram14_run0_eq : (box30343_7_gram12_right.bind (run row30343Orientation.signs 32 0xa0969076a0b4a074607470647093b043904390626052a081b041a041904150418031403164a993b843b876a865a83197b387938792a6a296a9b4a8b497b487b4a5b481b4ba74b174a17491745471)) = box30343_7_gram14_run0 := by decide +kernel

private def box30343_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram14_run0.bind (run row30343Orientation.signs 7 0xa0969076a0b4a074607470647093))).map Grid.toRows)
private def box30343_7_gram14_run32 : Option (Grid 12) := box30343_7_gram14_run32Rows.map Grid.ofRows
private theorem box30343_7_gram14_run32_eq : (box30343_7_gram14_run0.bind (run row30343Orientation.signs 7 0xa0969076a0b4a074607470647093)) = box30343_7_gram14_run32 := by decide +kernel

private theorem box30343_7_gram14_run : box30343_7_gram12_right.bind (run row30343Orientation.signs 39 0xa0969076a0b4a074607470647093b043904390626052a081b041a041904150418031403164a993b843b876a865a83197b387938792a6a296a9b4a8b497b487b4a5b481b4ba74b174a17491745471) = box30343_7_gram14_run32 :=
  run_from_eq row30343Orientation.signs 32 7 0xa0969076a0b4a074607470647093b043904390626052a081b041a041904150418031403164a993b843b876a865a83197b387938792a6a296a9b4a8b497b487b4a5b481b4ba74b174a17491745471 box30343_7_gram14_run0_eq (box30343_7_gram14_run32_eq)

def box30343_7_gram14 : Tree 12 := .close 39 0xa0969076a0b4a074607470647093b043904390626052a081b041a041904150418031403164a993b843b876a865a83197b387938792a6a296a9b4a8b497b487b4a5b481b4ba74b174a17491745471
private theorem box30343_7_gram14_checked : box30343_7_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box30343_7_gram14_run (by decide +kernel)

def box30343_7_gram12 : Tree 12 := .split 11 0xa39493b843b8b38787b4918454b181b4b1a481a4a174 4 7 (-87521714999834) box30343_7_gram13 box30343_7_gram14
private theorem box30343_7_gram12_checked : box30343_7_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box30343_7_gram12_run box30343_7_gram12_left_eq box30343_7_gram12_right_eq box30343_7_gram13_checked box30343_7_gram14_checked

def box30343_7_gram10 : Tree 12 := .split 21 0x74baba7474baba7474baa9b476a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74 1 7 (-106311653233047) box30343_7_gram11 box30343_7_gram12
private theorem box30343_7_gram10_checked : box30343_7_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box30343_7_gram10_run box30343_7_gram10_left_eq box30343_7_gram10_right_eq box30343_7_gram11_checked box30343_7_gram12_checked

private def box30343_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram9_right.bind (run row30343Orientation.signs 22 0x75b4547175b4547175b4547175b4547175b4547175b48073547143b853b7b397b38797b487b475b48794ba74))).map Grid.toRows)
private def box30343_7_gram15_run0 : Option (Grid 12) := box30343_7_gram15_run0Rows.map Grid.ofRows
private theorem box30343_7_gram15_run0_eq : (box30343_7_gram9_right.bind (run row30343Orientation.signs 22 0x75b4547175b4547175b4547175b4547175b4547175b48073547143b853b7b397b38797b487b475b48794ba74)) = box30343_7_gram15_run0 := by decide +kernel

private theorem box30343_7_gram15_run : box30343_7_gram9_right.bind (run row30343Orientation.signs 22 0x75b4547175b4547175b4547175b4547175b4547175b48073547143b853b7b397b38797b487b475b48794ba74) = box30343_7_gram15_run0 :=
  box30343_7_gram15_run0_eq

private def box30343_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram15_run0 0 0 1 7 (-106311653233047) false).map Grid.toRows)
private def box30343_7_gram15_left : Option (Grid 12) := box30343_7_gram15_leftRows.map Grid.ofRows
private theorem box30343_7_gram15_left_eq : splitChild? row30343Orientation.signs box30343_7_gram15_run0 0 0 1 7 (-106311653233047) false = box30343_7_gram15_left := by decide +kernel

private def box30343_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_7_gram15_run0 0 0 1 7 (-106311653233047) true).map Grid.toRows)
private def box30343_7_gram15_right : Option (Grid 12) := box30343_7_gram15_rightRows.map Grid.ofRows
private theorem box30343_7_gram15_right_eq : splitChild? row30343Orientation.signs box30343_7_gram15_run0 0 0 1 7 (-106311653233047) true = box30343_7_gram15_right := by decide +kernel

private def box30343_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram15_left.bind (run row30343Orientation.signs 32 0x40858075407587b485b475b45074709375839083807387535062408154714071745170517541531093b865a831b7b39753973197b38790a6a9b4a8b497b487b4a5b485b475b481b471b49184ba745074b1546052a0814081a971547174517541a04170415041803165a831b7b3973197a8b497b4a5b485b475b4a1b481b471b4ba74b174b15480734081547140717451754187b475b491b481b471b4b174a174b15454717451754181b975b491b4b174b15454717541))).map Grid.toRows)
private def box30343_7_gram16_run0 : Option (Grid 12) := box30343_7_gram16_run0Rows.map Grid.ofRows
private theorem box30343_7_gram16_run0_eq : (box30343_7_gram15_left.bind (run row30343Orientation.signs 32 0x40858075407587b485b475b45074709375839083807387535062408154714071745170517541531093b865a831b7b39753973197b38790a6a9b4a8b497b487b4a5b485b475b481b471b49184ba745074b1546052a0814081a971547174517541a04170415041803165a831b7b3973197a8b497b4a5b485b475b4a1b481b471b4ba74b174b15480734081547140717451754187b475b491b481b471b4b174a174b15454717451754181b975b491b4b174b15454717541)) = box30343_7_gram16_run0 := by decide +kernel

private def box30343_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram16_run0.bind (run row30343Orientation.signs 32 0x40858075407587b485b475b45074709375839083807387535062408154714071745170517541531093b865a831b7b39753973197b38790a6a9b4a8b497b487b4a5b485b475b481b471b49184ba745074b1546052a0814081a971547174517541a04170415041803165a831b7b3973197a8b497b4a5b4))).map Grid.toRows)
private def box30343_7_gram16_run32 : Option (Grid 12) := box30343_7_gram16_run32Rows.map Grid.ofRows
private theorem box30343_7_gram16_run32_eq : (box30343_7_gram16_run0.bind (run row30343Orientation.signs 32 0x40858075407587b485b475b45074709375839083807387535062408154714071745170517541531093b865a831b7b39753973197b38790a6a9b4a8b497b487b4a5b485b475b481b471b49184ba745074b1546052a0814081a971547174517541a04170415041803165a831b7b3973197a8b497b4a5b4)) = box30343_7_gram16_run32 := by decide +kernel

private def box30343_7_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram16_run32.bind (run row30343Orientation.signs 27 0x40858075407587b485b475b45074709375839083807387535062408154714071745170517541531093b865a831b7b39753973197b387))).map Grid.toRows)
private def box30343_7_gram16_run64 : Option (Grid 12) := box30343_7_gram16_run64Rows.map Grid.ofRows
private theorem box30343_7_gram16_run64_eq : (box30343_7_gram16_run32.bind (run row30343Orientation.signs 27 0x40858075407587b485b475b45074709375839083807387535062408154714071745170517541531093b865a831b7b39753973197b387)) = box30343_7_gram16_run64 := by decide +kernel

private theorem box30343_7_gram16_run : box30343_7_gram15_left.bind (run row30343Orientation.signs 91 0x40858075407587b485b475b45074709375839083807387535062408154714071745170517541531093b865a831b7b39753973197b38790a6a9b4a8b497b487b4a5b485b475b481b471b49184ba745074b1546052a0814081a971547174517541a04170415041803165a831b7b3973197a8b497b4a5b485b475b4a1b481b471b4ba74b174b15480734081547140717451754187b475b491b481b471b4b174a174b15454717451754181b975b491b4b174b15454717541) = box30343_7_gram16_run64 :=
  run_from_eq row30343Orientation.signs 32 59 0x40858075407587b485b475b45074709375839083807387535062408154714071745170517541531093b865a831b7b39753973197b38790a6a9b4a8b497b487b4a5b485b475b481b471b49184ba745074b1546052a0814081a971547174517541a04170415041803165a831b7b3973197a8b497b4a5b485b475b4a1b481b471b4ba74b174b15480734081547140717451754187b475b491b481b471b4b174a174b15454717451754181b975b491b4b174b15454717541 box30343_7_gram16_run0_eq (run_from_eq row30343Orientation.signs 32 27 0x40858075407587b485b475b45074709375839083807387535062408154714071745170517541531093b865a831b7b39753973197b38790a6a9b4a8b497b487b4a5b485b475b481b471b49184ba745074b1546052a0814081a971547174517541a04170415041803165a831b7b3973197a8b497b4a5b4 box30343_7_gram16_run32_eq (box30343_7_gram16_run64_eq))

def box30343_7_gram16 : Tree 12 := .close 91 0x40858075407587b485b475b45074709375839083807387535062408154714071745170517541531093b865a831b7b39753973197b38790a6a9b4a8b497b487b4a5b485b475b481b471b49184ba745074b1546052a0814081a971547174517541a04170415041803165a831b7b3973197a8b497b4a5b485b475b4a1b481b471b4ba74b174b15480734081547140717451754187b475b491b481b471b4b174a174b15454717451754181b975b491b4b174b15454717541
private theorem box30343_7_gram16_checked : box30343_7_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box30343_7_gram16_run (by decide +kernel)

private def box30343_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram15_right.bind (run row30343Orientation.signs 32 0x90a6a086a085a5b485b4a0b4b084508480544083b073a0739073807387537043504360524081547140717051531093b843b865a8539731974385a5b485b475b49084b374b354a354758380735043408154717051531093b843b853974385a5b4b374b35475838073504370514031531043b8438585b475b481b4b374b154504354714031531053973197438595b4918450434031531053973197438585b475b481b49184b15450435471403153104385504153105397319795b485b475b481b49184b154408154717041504175b481b4b1544081547175b481b4b154547181b975b491b4b154547175b4b17495715471))).map Grid.toRows)
private def box30343_7_gram17_run0 : Option (Grid 12) := box30343_7_gram17_run0Rows.map Grid.ofRows
private theorem box30343_7_gram17_run0_eq : (box30343_7_gram15_right.bind (run row30343Orientation.signs 32 0x90a6a086a085a5b485b4a0b4b084508480544083b073a0739073807387537043504360524081547140717051531093b843b865a8539731974385a5b485b475b49084b374b354a354758380735043408154717051531093b843b853974385a5b4b374b35475838073504370514031531043b8438585b475b481b4b374b154504354714031531053973197438595b4918450434031531053973197438585b475b481b49184b15450435471403153104385504153105397319795b485b475b481b49184b154408154717041504175b481b4b1544081547175b481b4b154547181b975b491b4b154547175b4b17495715471)) = box30343_7_gram17_run0 := by decide +kernel

private def box30343_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram17_run0.bind (run row30343Orientation.signs 32 0x90a6a086a085a5b485b4a0b4b084508480544083b073a0739073807387537043504360524081547140717051531093b843b865a8539731974385a5b485b475b49084b374b354a354758380735043408154717051531093b843b853974385a5b4b374b35475838073504370514031531043b8438585b475b481b4b374b154504354714031531053973197438595b4918450434031531053973197438585b475b481b49184b15450435471403153104385))).map Grid.toRows)
private def box30343_7_gram17_run32 : Option (Grid 12) := box30343_7_gram17_run32Rows.map Grid.ofRows
private theorem box30343_7_gram17_run32_eq : (box30343_7_gram17_run0.bind (run row30343Orientation.signs 32 0x90a6a086a085a5b485b4a0b4b084508480544083b073a0739073807387537043504360524081547140717051531093b843b865a8539731974385a5b485b475b49084b374b354a354758380735043408154717051531093b843b853974385a5b4b374b35475838073504370514031531043b8438585b475b481b4b374b154504354714031531053973197438595b4918450434031531053973197438585b475b481b49184b15450435471403153104385)) = box30343_7_gram17_run32 := by decide +kernel

private def box30343_7_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram17_run32.bind (run row30343Orientation.signs 32 0x90a6a086a085a5b485b4a0b4b084508480544083b073a0739073807387537043504360524081547140717051531093b843b865a8539731974385a5b485b475b49084b374b354a354758380735043408154717051531093b843b853974385a5b4b374b354758380735043705140315310))).map Grid.toRows)
private def box30343_7_gram17_run64 : Option (Grid 12) := box30343_7_gram17_run64Rows.map Grid.ofRows
private theorem box30343_7_gram17_run64_eq : (box30343_7_gram17_run32.bind (run row30343Orientation.signs 32 0x90a6a086a085a5b485b4a0b4b084508480544083b073a0739073807387537043504360524081547140717051531093b843b865a8539731974385a5b485b475b49084b374b354a354758380735043408154717051531093b843b853974385a5b4b374b354758380735043705140315310)) = box30343_7_gram17_run64 := by decide +kernel

private def box30343_7_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_7_gram17_run64.bind (run row30343Orientation.signs 24 0x90a6a086a085a5b485b4a0b4b084508480544083b073a0739073807387537043504360524081547140717051531093b8))).map Grid.toRows)
private def box30343_7_gram17_run96 : Option (Grid 12) := box30343_7_gram17_run96Rows.map Grid.ofRows
private theorem box30343_7_gram17_run96_eq : (box30343_7_gram17_run64.bind (run row30343Orientation.signs 24 0x90a6a086a085a5b485b4a0b4b084508480544083b073a0739073807387537043504360524081547140717051531093b8)) = box30343_7_gram17_run96 := by decide +kernel

private theorem box30343_7_gram17_run : box30343_7_gram15_right.bind (run row30343Orientation.signs 120 0x90a6a086a085a5b485b4a0b4b084508480544083b073a0739073807387537043504360524081547140717051531093b843b865a8539731974385a5b485b475b49084b374b354a354758380735043408154717051531093b843b853974385a5b4b374b35475838073504370514031531043b8438585b475b481b4b374b154504354714031531053973197438595b4918450434031531053973197438585b475b481b49184b15450435471403153104385504153105397319795b485b475b481b49184b154408154717041504175b481b4b1544081547175b481b4b154547181b975b491b4b154547175b4b17495715471) = box30343_7_gram17_run96 :=
  run_from_eq row30343Orientation.signs 32 88 0x90a6a086a085a5b485b4a0b4b084508480544083b073a0739073807387537043504360524081547140717051531093b843b865a8539731974385a5b485b475b49084b374b354a354758380735043408154717051531093b843b853974385a5b4b374b35475838073504370514031531043b8438585b475b481b4b374b154504354714031531053973197438595b4918450434031531053973197438585b475b481b49184b15450435471403153104385504153105397319795b485b475b481b49184b154408154717041504175b481b4b1544081547175b481b4b154547181b975b491b4b154547175b4b17495715471 box30343_7_gram17_run0_eq (run_from_eq row30343Orientation.signs 32 56 0x90a6a086a085a5b485b4a0b4b084508480544083b073a0739073807387537043504360524081547140717051531093b843b865a8539731974385a5b485b475b49084b374b354a354758380735043408154717051531093b843b853974385a5b4b374b35475838073504370514031531043b8438585b475b481b4b374b154504354714031531053973197438595b4918450434031531053973197438585b475b481b49184b15450435471403153104385 box30343_7_gram17_run32_eq (run_from_eq row30343Orientation.signs 32 24 0x90a6a086a085a5b485b4a0b4b084508480544083b073a0739073807387537043504360524081547140717051531093b843b865a8539731974385a5b485b475b49084b374b354a354758380735043408154717051531093b843b853974385a5b4b374b354758380735043705140315310 box30343_7_gram17_run64_eq (box30343_7_gram17_run96_eq)))

def box30343_7_gram17 : Tree 12 := .close 120 0x90a6a086a085a5b485b4a0b4b084508480544083b073a0739073807387537043504360524081547140717051531093b843b865a8539731974385a5b485b475b49084b374b354a354758380735043408154717051531093b843b853974385a5b4b374b35475838073504370514031531043b8438585b475b481b4b374b154504354714031531053973197438595b4918450434031531053973197438585b475b481b49184b15450435471403153104385504153105397319795b485b475b481b49184b154408154717041504175b481b4b1544081547175b481b4b154547181b975b491b4b154547175b4b17495715471
private theorem box30343_7_gram17_checked : box30343_7_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box30343_7_gram17_run (by decide +kernel)

def box30343_7_gram15 : Tree 12 := .split 22 0x75b4547175b4547175b4547175b4547175b4547175b48073547143b853b7b397b38797b487b475b48794ba74 1 7 (-106311653233047) box30343_7_gram16 box30343_7_gram17
private theorem box30343_7_gram15_checked : box30343_7_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box30343_7_gram15_run box30343_7_gram15_left_eq box30343_7_gram15_right_eq box30343_7_gram16_checked box30343_7_gram17_checked

def box30343_7_gram9 : Tree 12 := .split 0 0x0 4 7 (-71278144098616) box30343_7_gram10 box30343_7_gram15
private theorem box30343_7_gram9_checked : box30343_7_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_7_gram9_run box30343_7_gram9_left_eq box30343_7_gram9_right_eq box30343_7_gram10_checked box30343_7_gram15_checked

def box30343_7_gram1 : Tree 12 := .split 0 0x0 1 7 (-135451276010538) box30343_7_gram2 box30343_7_gram9
theorem box30343_7_gram1_checked : box30343_7_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_7_gram1_run box30343_7_gram1_left_eq box30343_7_gram1_right_eq box30343_7_gram2_checked box30343_7_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

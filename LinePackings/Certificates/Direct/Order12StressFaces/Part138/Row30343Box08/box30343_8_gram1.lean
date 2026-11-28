module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box08.Bounds

/-! # Gram checks for row 30343 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_8_gram1_run : box30343_8_gram0_left.bind (run row30343Orientation.signs 0 0x0) = box30343_8_gram0_left :=
  run_from_zero row30343Orientation.signs 0 box30343_8_gram0_left

private def box30343_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram0_left 0 0 1 7 (-135742488996698) false).map Grid.toRows)
private def box30343_8_gram1_left : Option (Grid 12) := box30343_8_gram1_leftRows.map Grid.ofRows
private theorem box30343_8_gram1_left_eq : splitChild? row30343Orientation.signs box30343_8_gram0_left 0 0 1 7 (-135742488996698) false = box30343_8_gram1_left := by decide +kernel

private def box30343_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram0_left 0 0 1 7 (-135742488996698) true).map Grid.toRows)
private def box30343_8_gram1_right : Option (Grid 12) := box30343_8_gram1_rightRows.map Grid.ofRows
private theorem box30343_8_gram1_right_eq : splitChild? row30343Orientation.signs box30343_8_gram0_left 0 0 1 7 (-135742488996698) true = box30343_8_gram1_right := by decide +kernel

private theorem box30343_8_gram2_run : box30343_8_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_8_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_8_gram1_left

private def box30343_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram1_left 0 0 4 7 (-71574907458797) false).map Grid.toRows)
private def box30343_8_gram2_left : Option (Grid 12) := box30343_8_gram2_leftRows.map Grid.ofRows
private theorem box30343_8_gram2_left_eq : splitChild? row30343Orientation.signs box30343_8_gram1_left 0 0 4 7 (-71574907458797) false = box30343_8_gram2_left := by decide +kernel

private def box30343_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram1_left 0 0 4 7 (-71574907458797) true).map Grid.toRows)
private def box30343_8_gram2_right : Option (Grid 12) := box30343_8_gram2_rightRows.map Grid.ofRows
private theorem box30343_8_gram2_right_eq : splitChild? row30343Orientation.signs box30343_8_gram1_left 0 0 4 7 (-71574907458797) true = box30343_8_gram2_right := by decide +kernel

private def box30343_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram2_left.bind (run row30343Orientation.signs 32 0x93b8b38787b471935471754174ba91a4ba74a174719374ba93b8b387a9b487b491a4ba74a17474baba7474ba76a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74))).map Grid.toRows)
private def box30343_8_gram3_run0 : Option (Grid 12) := box30343_8_gram3_run0Rows.map Grid.ofRows
private theorem box30343_8_gram3_run0_eq : (box30343_8_gram2_left.bind (run row30343Orientation.signs 32 0x93b8b38787b471935471754174ba91a4ba74a174719374ba93b8b387a9b487b491a4ba74a17474baba7474ba76a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74)) = box30343_8_gram3_run0 := by decide +kernel

private def box30343_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram3_run0.bind (run row30343Orientation.signs 5 0x93b8b38787b471935471))).map Grid.toRows)
private def box30343_8_gram3_run32 : Option (Grid 12) := box30343_8_gram3_run32Rows.map Grid.ofRows
private theorem box30343_8_gram3_run32_eq : (box30343_8_gram3_run0.bind (run row30343Orientation.signs 5 0x93b8b38787b471935471)) = box30343_8_gram3_run32 := by decide +kernel

private theorem box30343_8_gram3_run : box30343_8_gram2_left.bind (run row30343Orientation.signs 37 0x93b8b38787b471935471754174ba91a4ba74a174719374ba93b8b387a9b487b491a4ba74a17474baba7474ba76a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74) = box30343_8_gram3_run32 :=
  run_from_eq row30343Orientation.signs 32 5 0x93b8b38787b471935471754174ba91a4ba74a174719374ba93b8b387a9b487b491a4ba74a17474baba7474ba76a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74 box30343_8_gram3_run0_eq (box30343_8_gram3_run32_eq)

private def box30343_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram3_run32 0 0 1 7 (-162642335052087) false).map Grid.toRows)
private def box30343_8_gram3_left : Option (Grid 12) := box30343_8_gram3_leftRows.map Grid.ofRows
private theorem box30343_8_gram3_left_eq : splitChild? row30343Orientation.signs box30343_8_gram3_run32 0 0 1 7 (-162642335052087) false = box30343_8_gram3_left := by decide +kernel

private def box30343_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram3_run32 0 0 1 7 (-162642335052087) true).map Grid.toRows)
private def box30343_8_gram3_right : Option (Grid 12) := box30343_8_gram3_rightRows.map Grid.ofRows
private theorem box30343_8_gram3_right_eq : splitChild? row30343Orientation.signs box30343_8_gram3_run32 0 0 1 7 (-162642335052087) true = box30343_8_gram3_right := by decide +kernel

private def box30343_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram3_left.bind (run row30343Orientation.signs 32 0xb054405350626091908140815471745175415341543161808160613086b961a943b8b6a865a850a8b09853b7319780976097b387908790a6a9b497b487b4a5b485b475b4a1b481b471b491a49084ba74b154b0836052b691b3916391547174517541a041704154318031403143b865a861a850a853b7a1b73197a5b485b475b4a1b481b471b491a461a4b174b1547193b391407175415341a041543153b7a1b73197b38797b487b475b4a1b491a4a894ba74b174b15471935471407175415341543174ba81b943b876a853b7a1b73197a9b497b475b4a1b491a4ba74a174b154719354717541))).map Grid.toRows)
private def box30343_8_gram4_run0 : Option (Grid 12) := box30343_8_gram4_run0Rows.map Grid.ofRows
private theorem box30343_8_gram4_run0_eq : (box30343_8_gram3_left.bind (run row30343Orientation.signs 32 0xb054405350626091908140815471745175415341543161808160613086b961a943b8b6a865a850a8b09853b7319780976097b387908790a6a9b497b487b4a5b485b475b4a1b481b471b491a49084ba74b154b0836052b691b3916391547174517541a041704154318031403143b865a861a850a853b7a1b73197a5b485b475b4a1b481b471b491a461a4b174b1547193b391407175415341a041543153b7a1b73197b38797b487b475b4a1b491a4a894ba74b174b15471935471407175415341543174ba81b943b876a853b7a1b73197a9b497b475b4a1b491a4ba74a174b154719354717541)) = box30343_8_gram4_run0 := by decide +kernel

private def box30343_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram4_run0.bind (run row30343Orientation.signs 32 0xb054405350626091908140815471745175415341543161808160613086b961a943b8b6a865a850a8b09853b7319780976097b387908790a6a9b497b487b4a5b485b475b4a1b481b471b491a49084ba74b154b0836052b691b3916391547174517541a041704154318031403143b865a861a850a853b7a1b73197a5b485b475b4a1b481b471b491a461a4b174b1547193b391407175415341a041543153b7a1b73197b38797b4))).map Grid.toRows)
private def box30343_8_gram4_run32 : Option (Grid 12) := box30343_8_gram4_run32Rows.map Grid.ofRows
private theorem box30343_8_gram4_run32_eq : (box30343_8_gram4_run0.bind (run row30343Orientation.signs 32 0xb054405350626091908140815471745175415341543161808160613086b961a943b8b6a865a850a8b09853b7319780976097b387908790a6a9b497b487b4a5b485b475b4a1b481b471b491a49084ba74b154b0836052b691b3916391547174517541a041704154318031403143b865a861a850a853b7a1b73197a5b485b475b4a1b481b471b491a461a4b174b1547193b391407175415341a041543153b7a1b73197b38797b4)) = box30343_8_gram4_run32 := by decide +kernel

private def box30343_8_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram4_run32.bind (run row30343Orientation.signs 32 0xb054405350626091908140815471745175415341543161808160613086b961a943b8b6a865a850a8b09853b7319780976097b387908790a6a9b497b487b4a5b485b475b4a1b481b471b491a49084ba74b154b0836052b691b3916391547174517541a0417041))).map Grid.toRows)
private def box30343_8_gram4_run64 : Option (Grid 12) := box30343_8_gram4_run64Rows.map Grid.ofRows
private theorem box30343_8_gram4_run64_eq : (box30343_8_gram4_run32.bind (run row30343Orientation.signs 32 0xb054405350626091908140815471745175415341543161808160613086b961a943b8b6a865a850a8b09853b7319780976097b387908790a6a9b497b487b4a5b485b475b4a1b481b471b491a49084ba74b154b0836052b691b3916391547174517541a0417041)) = box30343_8_gram4_run64 := by decide +kernel

private def box30343_8_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram4_run64.bind (run row30343Orientation.signs 19 0xb054405350626091908140815471745175415341543161808160613086b961a943b8b6a865a8))).map Grid.toRows)
private def box30343_8_gram4_run96 : Option (Grid 12) := box30343_8_gram4_run96Rows.map Grid.ofRows
private theorem box30343_8_gram4_run96_eq : (box30343_8_gram4_run64.bind (run row30343Orientation.signs 19 0xb054405350626091908140815471745175415341543161808160613086b961a943b8b6a865a8)) = box30343_8_gram4_run96 := by decide +kernel

private theorem box30343_8_gram4_run : box30343_8_gram3_left.bind (run row30343Orientation.signs 115 0xb054405350626091908140815471745175415341543161808160613086b961a943b8b6a865a850a8b09853b7319780976097b387908790a6a9b497b487b4a5b485b475b4a1b481b471b491a49084ba74b154b0836052b691b3916391547174517541a041704154318031403143b865a861a850a853b7a1b73197a5b485b475b4a1b481b471b491a461a4b174b1547193b391407175415341a041543153b7a1b73197b38797b487b475b4a1b491a4a894ba74b174b15471935471407175415341543174ba81b943b876a853b7a1b73197a9b497b475b4a1b491a4ba74a174b154719354717541) = box30343_8_gram4_run96 :=
  run_from_eq row30343Orientation.signs 32 83 0xb054405350626091908140815471745175415341543161808160613086b961a943b8b6a865a850a8b09853b7319780976097b387908790a6a9b497b487b4a5b485b475b4a1b481b471b491a49084ba74b154b0836052b691b3916391547174517541a041704154318031403143b865a861a850a853b7a1b73197a5b485b475b4a1b481b471b491a461a4b174b1547193b391407175415341a041543153b7a1b73197b38797b487b475b4a1b491a4a894ba74b174b15471935471407175415341543174ba81b943b876a853b7a1b73197a9b497b475b4a1b491a4ba74a174b154719354717541 box30343_8_gram4_run0_eq (run_from_eq row30343Orientation.signs 32 51 0xb054405350626091908140815471745175415341543161808160613086b961a943b8b6a865a850a8b09853b7319780976097b387908790a6a9b497b487b4a5b485b475b4a1b481b471b491a49084ba74b154b0836052b691b3916391547174517541a041704154318031403143b865a861a850a853b7a1b73197a5b485b475b4a1b481b471b491a461a4b174b1547193b391407175415341a041543153b7a1b73197b38797b4 box30343_8_gram4_run32_eq (run_from_eq row30343Orientation.signs 32 19 0xb054405350626091908140815471745175415341543161808160613086b961a943b8b6a865a850a8b09853b7319780976097b387908790a6a9b497b487b4a5b485b475b4a1b481b471b491a49084ba74b154b0836052b691b3916391547174517541a0417041 box30343_8_gram4_run64_eq (box30343_8_gram4_run96_eq)))

def box30343_8_gram4 : Tree 12 := .close 115 0xb054405350626091908140815471745175415341543161808160613086b961a943b8b6a865a850a8b09853b7319780976097b387908790a6a9b497b487b4a5b485b475b4a1b481b471b491a49084ba74b154b0836052b691b3916391547174517541a041704154318031403143b865a861a850a853b7a1b73197a5b485b475b4a1b481b471b491a461a4b174b1547193b391407175415341a041543153b7a1b73197b38797b487b475b4a1b491a4a894ba74b174b15471935471407175415341543174ba81b943b876a853b7a1b73197a9b497b475b4a1b491a4ba74a174b154719354717541
private theorem box30343_8_gram4_checked : box30343_8_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box30343_8_gram4_run (by decide +kernel)

private def box30343_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram3_right.bind (run row30343Orientation.signs 32 0xb9828230321021ba82b9b2a892a8a1b7329792a6a2868076a2857285a5b485b475b472b4a1b4b254b1547083821082ba42ba21baa2868076605254714251821021ba65a8a1b75087a2868076a5b485b475b47254708360525471821065a85087807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b6a5b485b475b4b2545471425181b9b6a876a842b642a672b5b29597b487b495b475b4a894b694ba74b174b154547174ba64a9b6a892a6a296a9b475b49584ba74807354717041))).map Grid.toRows)
private def box30343_8_gram5_run0 : Option (Grid 12) := box30343_8_gram5_run0Rows.map Grid.ofRows
private theorem box30343_8_gram5_run0_eq : (box30343_8_gram3_right.bind (run row30343Orientation.signs 32 0xb9828230321021ba82b9b2a892a8a1b7329792a6a2868076a2857285a5b485b475b472b4a1b4b254b1547083821082ba42ba21baa2868076605254714251821021ba65a8a1b75087a2868076a5b485b475b47254708360525471821065a85087807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b6a5b485b475b4b2545471425181b9b6a876a842b642a672b5b29597b487b495b475b4a894b694ba74b174b154547174ba64a9b6a892a6a296a9b475b49584ba74807354717041)) = box30343_8_gram5_run0 := by decide +kernel

private def box30343_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram5_run0.bind (run row30343Orientation.signs 32 0xb9828230321021ba82b9b2a892a8a1b7329792a6a2868076a2857285a5b485b475b472b4a1b4b254b1547083821082ba42ba21baa2868076605254714251821021ba65a8a1b75087a2868076a5b485b475b47254708360525471821065a85087807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b6a5b485b475b4))).map Grid.toRows)
private def box30343_8_gram5_run32 : Option (Grid 12) := box30343_8_gram5_run32Rows.map Grid.ofRows
private theorem box30343_8_gram5_run32_eq : (box30343_8_gram5_run0.bind (run row30343Orientation.signs 32 0xb9828230321021ba82b9b2a892a8a1b7329792a6a2868076a2857285a5b485b475b472b4a1b4b254b1547083821082ba42ba21baa2868076605254714251821021ba65a8a1b75087a2868076a5b485b475b47254708360525471821065a85087807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b6a5b485b475b4)) = box30343_8_gram5_run32 := by decide +kernel

private def box30343_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram5_run32.bind (run row30343Orientation.signs 32 0xb9828230321021ba82b9b2a892a8a1b7329792a6a2868076a2857285a5b485b475b472b4a1b4b254b1547083821082ba42ba21baa2868076605254714251821021ba65a8a1b7))).map Grid.toRows)
private def box30343_8_gram5_run64 : Option (Grid 12) := box30343_8_gram5_run64Rows.map Grid.ofRows
private theorem box30343_8_gram5_run64_eq : (box30343_8_gram5_run32.bind (run row30343Orientation.signs 32 0xb9828230321021ba82b9b2a892a8a1b7329792a6a2868076a2857285a5b485b475b472b4a1b4b254b1547083821082ba42ba21baa2868076605254714251821021ba65a8a1b7)) = box30343_8_gram5_run64 := by decide +kernel

private def box30343_8_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram5_run64.bind (run row30343Orientation.signs 3 0xb98282303210))).map Grid.toRows)
private def box30343_8_gram5_run96 : Option (Grid 12) := box30343_8_gram5_run96Rows.map Grid.ofRows
private theorem box30343_8_gram5_run96_eq : (box30343_8_gram5_run64.bind (run row30343Orientation.signs 3 0xb98282303210)) = box30343_8_gram5_run96 := by decide +kernel

private theorem box30343_8_gram5_run : box30343_8_gram3_right.bind (run row30343Orientation.signs 99 0xb9828230321021ba82b9b2a892a8a1b7329792a6a2868076a2857285a5b485b475b472b4a1b4b254b1547083821082ba42ba21baa2868076605254714251821021ba65a8a1b75087a2868076a5b485b475b47254708360525471821065a85087807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b6a5b485b475b4b2545471425181b9b6a876a842b642a672b5b29597b487b495b475b4a894b694ba74b174b154547174ba64a9b6a892a6a296a9b475b49584ba74807354717041) = box30343_8_gram5_run96 :=
  run_from_eq row30343Orientation.signs 32 67 0xb9828230321021ba82b9b2a892a8a1b7329792a6a2868076a2857285a5b485b475b472b4a1b4b254b1547083821082ba42ba21baa2868076605254714251821021ba65a8a1b75087a2868076a5b485b475b47254708360525471821065a85087807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b6a5b485b475b4b2545471425181b9b6a876a842b642a672b5b29597b487b495b475b4a894b694ba74b174b154547174ba64a9b6a892a6a296a9b475b49584ba74807354717041 box30343_8_gram5_run0_eq (run_from_eq row30343Orientation.signs 32 35 0xb9828230321021ba82b9b2a892a8a1b7329792a6a2868076a2857285a5b485b475b472b4a1b4b254b1547083821082ba42ba21baa2868076605254714251821021ba65a8a1b75087a2868076a5b485b475b47254708360525471821065a85087807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b6a5b485b475b4 box30343_8_gram5_run32_eq (run_from_eq row30343Orientation.signs 32 3 0xb9828230321021ba82b9b2a892a8a1b7329792a6a2868076a2857285a5b485b475b472b4a1b4b254b1547083821082ba42ba21baa2868076605254714251821021ba65a8a1b7 box30343_8_gram5_run64_eq (box30343_8_gram5_run96_eq)))

def box30343_8_gram5 : Tree 12 := .close 99 0xb9828230321021ba82b9b2a892a8a1b7329792a6a2868076a2857285a5b485b475b472b4a1b4b254b1547083821082ba42ba21baa2868076605254714251821021ba65a8a1b75087a2868076a5b485b475b47254708360525471821065a85087807621b5a5b485b475b4a1b481b4b254b15460525471425182b965a8508742b6a5b485b475b4b2545471425181b9b6a876a842b642a672b5b29597b487b495b475b4a894b694ba74b174b154547174ba64a9b6a892a6a296a9b475b49584ba74807354717041
private theorem box30343_8_gram5_checked : box30343_8_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box30343_8_gram5_run (by decide +kernel)

def box30343_8_gram3 : Tree 12 := .split 37 0x93b8b38787b471935471754174ba91a4ba74a174719374ba93b8b387a9b487b491a4ba74a17474baba7474ba76a4ba7474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74 1 7 (-162642335052087) box30343_8_gram4 box30343_8_gram5
private theorem box30343_8_gram3_checked : box30343_8_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_8_gram3_run box30343_8_gram3_left_eq box30343_8_gram3_right_eq box30343_8_gram4_checked box30343_8_gram5_checked

private def box30343_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram2_right.bind (run row30343Orientation.signs 8 0x75b454b17541b15454b1b15454b1b174))).map Grid.toRows)
private def box30343_8_gram6_run0 : Option (Grid 12) := box30343_8_gram6_run0Rows.map Grid.ofRows
private theorem box30343_8_gram6_run0_eq : (box30343_8_gram2_right.bind (run row30343Orientation.signs 8 0x75b454b17541b15454b1b15454b1b174)) = box30343_8_gram6_run0 := by decide +kernel

private theorem box30343_8_gram6_run : box30343_8_gram2_right.bind (run row30343Orientation.signs 8 0x75b454b17541b15454b1b15454b1b174) = box30343_8_gram6_run0 :=
  box30343_8_gram6_run0_eq

private def box30343_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram6_run0 0 0 1 7 (-164222871065956) false).map Grid.toRows)
private def box30343_8_gram6_left : Option (Grid 12) := box30343_8_gram6_leftRows.map Grid.ofRows
private theorem box30343_8_gram6_left_eq : splitChild? row30343Orientation.signs box30343_8_gram6_run0 0 0 1 7 (-164222871065956) false = box30343_8_gram6_left := by decide +kernel

private def box30343_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram6_run0 0 0 1 7 (-164222871065956) true).map Grid.toRows)
private def box30343_8_gram6_right : Option (Grid 12) := box30343_8_gram6_rightRows.map Grid.ofRows
private theorem box30343_8_gram6_right_eq : splitChild? row30343Orientation.signs box30343_8_gram6_run0 0 0 1 7 (-164222871065956) true = box30343_8_gram6_right := by decide +kernel

private def box30343_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram6_left.bind (run row30343Orientation.signs 16 0x5041503154b753b731b7b38787b475b471b48794b174b1545471407174517541))).map Grid.toRows)
private def box30343_8_gram7_run0 : Option (Grid 12) := box30343_8_gram7_run0Rows.map Grid.ofRows
private theorem box30343_8_gram7_run0_eq : (box30343_8_gram6_left.bind (run row30343Orientation.signs 16 0x5041503154b753b731b7b38787b475b471b48794b174b1545471407174517541)) = box30343_8_gram7_run0 := by decide +kernel

private theorem box30343_8_gram7_run : box30343_8_gram6_left.bind (run row30343Orientation.signs 16 0x5041503154b753b731b7b38787b475b471b48794b174b1545471407174517541) = box30343_8_gram7_run0 :=
  box30343_8_gram7_run0_eq

def box30343_8_gram7 : Tree 12 := .close 16 0x5041503154b753b731b7b38787b475b471b48794b174b1545471407174517541
private theorem box30343_8_gram7_checked : box30343_8_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box30343_8_gram7_run (by decide +kernel)

private def box30343_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram6_right.bind (run row30343Orientation.signs 6 0x754154b77451754175b45471))).map Grid.toRows)
private def box30343_8_gram8_run0 : Option (Grid 12) := box30343_8_gram8_run0Rows.map Grid.ofRows
private theorem box30343_8_gram8_run0_eq : (box30343_8_gram6_right.bind (run row30343Orientation.signs 6 0x754154b77451754175b45471)) = box30343_8_gram8_run0 := by decide +kernel

private theorem box30343_8_gram8_run : box30343_8_gram6_right.bind (run row30343Orientation.signs 6 0x754154b77451754175b45471) = box30343_8_gram8_run0 :=
  box30343_8_gram8_run0_eq

def box30343_8_gram8 : Tree 12 := .close 6 0x754154b77451754175b45471
private theorem box30343_8_gram8_checked : box30343_8_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box30343_8_gram8_run (by decide +kernel)

def box30343_8_gram6 : Tree 12 := .split 8 0x75b454b17541b15454b1b15454b1b174 1 7 (-164222871065956) box30343_8_gram7 box30343_8_gram8
private theorem box30343_8_gram6_checked : box30343_8_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box30343_8_gram6_run box30343_8_gram6_left_eq box30343_8_gram6_right_eq box30343_8_gram7_checked box30343_8_gram8_checked

def box30343_8_gram2 : Tree 12 := .split 0 0x0 4 7 (-71574907458797) box30343_8_gram3 box30343_8_gram6
private theorem box30343_8_gram2_checked : box30343_8_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_8_gram2_run box30343_8_gram2_left_eq box30343_8_gram2_right_eq box30343_8_gram3_checked box30343_8_gram6_checked

private theorem box30343_8_gram9_run : box30343_8_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_8_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_8_gram1_right

private def box30343_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram1_right 0 0 4 7 (-71574907458797) false).map Grid.toRows)
private def box30343_8_gram9_left : Option (Grid 12) := box30343_8_gram9_leftRows.map Grid.ofRows
private theorem box30343_8_gram9_left_eq : splitChild? row30343Orientation.signs box30343_8_gram1_right 0 0 4 7 (-71574907458797) false = box30343_8_gram9_left := by decide +kernel

private def box30343_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram1_right 0 0 4 7 (-71574907458797) true).map Grid.toRows)
private def box30343_8_gram9_right : Option (Grid 12) := box30343_8_gram9_rightRows.map Grid.ofRows
private theorem box30343_8_gram9_right_eq : splitChild? row30343Orientation.signs box30343_8_gram1_right 0 0 4 7 (-71574907458797) true = box30343_8_gram9_right := by decide +kernel

private def box30343_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram9_left.bind (run row30343Orientation.signs 15 0x74ba76a4ba7474ba64a964a8a9b4a8948794ba74a9b497b474baa9b8ba74))).map Grid.toRows)
private def box30343_8_gram10_run0 : Option (Grid 12) := box30343_8_gram10_run0Rows.map Grid.ofRows
private theorem box30343_8_gram10_run0_eq : (box30343_8_gram9_left.bind (run row30343Orientation.signs 15 0x74ba76a4ba7474ba64a964a8a9b4a8948794ba74a9b497b474baa9b8ba74)) = box30343_8_gram10_run0 := by decide +kernel

private theorem box30343_8_gram10_run : box30343_8_gram9_left.bind (run row30343Orientation.signs 15 0x74ba76a4ba7474ba64a964a8a9b4a8948794ba74a9b497b474baa9b8ba74) = box30343_8_gram10_run0 :=
  box30343_8_gram10_run0_eq

private def box30343_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram10_run0 0 0 1 7 (-107262106927440) false).map Grid.toRows)
private def box30343_8_gram10_left : Option (Grid 12) := box30343_8_gram10_leftRows.map Grid.ofRows
private theorem box30343_8_gram10_left_eq : splitChild? row30343Orientation.signs box30343_8_gram10_run0 0 0 1 7 (-107262106927440) false = box30343_8_gram10_left := by decide +kernel

private def box30343_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram10_run0 0 0 1 7 (-107262106927440) true).map Grid.toRows)
private def box30343_8_gram10_right : Option (Grid 12) := box30343_8_gram10_rightRows.map Grid.ofRows
private theorem box30343_8_gram10_right_eq : splitChild? row30343Orientation.signs box30343_8_gram10_run0 0 0 1 7 (-107262106927440) true = box30343_8_gram10_right := by decide +kernel

private def box30343_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram10_left.bind (run row30343Orientation.signs 32 0x432121303120321042ba21baa29692b4b2543254534254714251213032105397319742b621b595b475b49184b254325454714251539742b695b475b481b4b254b154547142b64296b29595b475b45471425193b843b8b6a853b7b38792a697b487b475b495a4b694547174ba64a964a8a9b4a5b475b481a4a894ba74b174a1745471))).map Grid.toRows)
private def box30343_8_gram11_run0 : Option (Grid 12) := box30343_8_gram11_run0Rows.map Grid.ofRows
private theorem box30343_8_gram11_run0_eq : (box30343_8_gram10_left.bind (run row30343Orientation.signs 32 0x432121303120321042ba21baa29692b4b2543254534254714251213032105397319742b621b595b475b49184b254325454714251539742b695b475b481b4b254b154547142b64296b29595b475b45471425193b843b8b6a853b7b38792a697b487b475b495a4b694547174ba64a964a8a9b4a5b475b481a4a894ba74b174a1745471)) = box30343_8_gram11_run0 := by decide +kernel

private def box30343_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram11_run0.bind (run row30343Orientation.signs 32 0x432121303120321042ba21baa29692b4b2543254534254714251213032105397319742b621b595b475b49184b254325454714251539742b695b475b481b4b254b154))).map Grid.toRows)
private def box30343_8_gram11_run32 : Option (Grid 12) := box30343_8_gram11_run32Rows.map Grid.ofRows
private theorem box30343_8_gram11_run32_eq : (box30343_8_gram11_run0.bind (run row30343Orientation.signs 32 0x432121303120321042ba21baa29692b4b2543254534254714251213032105397319742b621b595b475b49184b254325454714251539742b695b475b481b4b254b154)) = box30343_8_gram11_run32 := by decide +kernel

private def box30343_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram11_run32.bind (run row30343Orientation.signs 1 0x4321))).map Grid.toRows)
private def box30343_8_gram11_run64 : Option (Grid 12) := box30343_8_gram11_run64Rows.map Grid.ofRows
private theorem box30343_8_gram11_run64_eq : (box30343_8_gram11_run32.bind (run row30343Orientation.signs 1 0x4321)) = box30343_8_gram11_run64 := by decide +kernel

private theorem box30343_8_gram11_run : box30343_8_gram10_left.bind (run row30343Orientation.signs 65 0x432121303120321042ba21baa29692b4b2543254534254714251213032105397319742b621b595b475b49184b254325454714251539742b695b475b481b4b254b154547142b64296b29595b475b45471425193b843b8b6a853b7b38792a697b487b475b495a4b694547174ba64a964a8a9b4a5b475b481a4a894ba74b174a1745471) = box30343_8_gram11_run64 :=
  run_from_eq row30343Orientation.signs 32 33 0x432121303120321042ba21baa29692b4b2543254534254714251213032105397319742b621b595b475b49184b254325454714251539742b695b475b481b4b254b154547142b64296b29595b475b45471425193b843b8b6a853b7b38792a697b487b475b495a4b694547174ba64a964a8a9b4a5b475b481a4a894ba74b174a1745471 box30343_8_gram11_run0_eq (run_from_eq row30343Orientation.signs 32 1 0x432121303120321042ba21baa29692b4b2543254534254714251213032105397319742b621b595b475b49184b254325454714251539742b695b475b481b4b254b154 box30343_8_gram11_run32_eq (box30343_8_gram11_run64_eq))

def box30343_8_gram11 : Tree 12 := .close 65 0x432121303120321042ba21baa29692b4b2543254534254714251213032105397319742b621b595b475b49184b254325454714251539742b695b475b481b4b254b154547142b64296b29595b475b45471425193b843b8b6a853b7b38792a697b487b475b495a4b694547174ba64a964a8a9b4a5b475b481a4a894ba74b174a1745471
private theorem box30343_8_gram11_checked : box30343_8_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box30343_8_gram11_run (by decide +kernel)

private def box30343_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram10_right.bind (run row30343Orientation.signs 7 0x918454b181b4b1a481a4a894a174))).map Grid.toRows)
private def box30343_8_gram12_run0 : Option (Grid 12) := box30343_8_gram12_run0Rows.map Grid.ofRows
private theorem box30343_8_gram12_run0_eq : (box30343_8_gram10_right.bind (run row30343Orientation.signs 7 0x918454b181b4b1a481a4a894a174)) = box30343_8_gram12_run0 := by decide +kernel

private theorem box30343_8_gram12_run : box30343_8_gram10_right.bind (run row30343Orientation.signs 7 0x918454b181b4b1a481a4a894a174) = box30343_8_gram12_run0 :=
  box30343_8_gram12_run0_eq

private def box30343_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram12_run0 0 0 4 7 (-87374122080699) false).map Grid.toRows)
private def box30343_8_gram12_left : Option (Grid 12) := box30343_8_gram12_leftRows.map Grid.ofRows
private theorem box30343_8_gram12_left_eq : splitChild? row30343Orientation.signs box30343_8_gram12_run0 0 0 4 7 (-87374122080699) false = box30343_8_gram12_left := by decide +kernel

private def box30343_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram12_run0 0 0 4 7 (-87374122080699) true).map Grid.toRows)
private def box30343_8_gram12_right : Option (Grid 12) := box30343_8_gram12_rightRows.map Grid.ofRows
private theorem box30343_8_gram12_right_eq : splitChild? row30343Orientation.signs box30343_8_gram12_run0 0 0 4 7 (-87374122080699) true = box30343_8_gram12_right := by decide +kernel

private def box30343_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram12_left.bind (run row30343Orientation.signs 29 0x61306310639731976174607470436052709190415041403174ba64a993b863b843b8b6a876a865a864a83197b387a9b4a8b497b487b4a5b4ba74))).map Grid.toRows)
private def box30343_8_gram13_run0 : Option (Grid 12) := box30343_8_gram13_run0Rows.map Grid.ofRows
private theorem box30343_8_gram13_run0_eq : (box30343_8_gram12_left.bind (run row30343Orientation.signs 29 0x61306310639731976174607470436052709190415041403174ba64a993b863b843b8b6a876a865a864a83197b387a9b4a8b497b487b4a5b4ba74)) = box30343_8_gram13_run0 := by decide +kernel

private theorem box30343_8_gram13_run : box30343_8_gram12_left.bind (run row30343Orientation.signs 29 0x61306310639731976174607470436052709190415041403174ba64a993b863b843b8b6a876a865a864a83197b387a9b4a8b497b487b4a5b4ba74) = box30343_8_gram13_run0 :=
  box30343_8_gram13_run0_eq

def box30343_8_gram13 : Tree 12 := .close 29 0x61306310639731976174607470436052709190415041403174ba64a993b863b843b8b6a876a865a864a83197b387a9b4a8b497b487b4a5b4ba74
private theorem box30343_8_gram13_checked : box30343_8_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box30343_8_gram13_run (by decide +kernel)

private def box30343_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram12_right.bind (run row30343Orientation.signs 30 0x93103197907676a46074709390626052709190415041403164a993b843b876a865a864a83197b387938792a6a296a9b4a8b497b487b4a5b4ba745471))).map Grid.toRows)
private def box30343_8_gram14_run0 : Option (Grid 12) := box30343_8_gram14_run0Rows.map Grid.ofRows
private theorem box30343_8_gram14_run0_eq : (box30343_8_gram12_right.bind (run row30343Orientation.signs 30 0x93103197907676a46074709390626052709190415041403164a993b843b876a865a864a83197b387938792a6a296a9b4a8b497b487b4a5b4ba745471)) = box30343_8_gram14_run0 := by decide +kernel

private theorem box30343_8_gram14_run : box30343_8_gram12_right.bind (run row30343Orientation.signs 30 0x93103197907676a46074709390626052709190415041403164a993b843b876a865a864a83197b387938792a6a296a9b4a8b497b487b4a5b4ba745471) = box30343_8_gram14_run0 :=
  box30343_8_gram14_run0_eq

def box30343_8_gram14 : Tree 12 := .close 30 0x93103197907676a46074709390626052709190415041403164a993b843b876a865a864a83197b387938792a6a296a9b4a8b497b487b4a5b4ba745471
private theorem box30343_8_gram14_checked : box30343_8_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box30343_8_gram14_run (by decide +kernel)

def box30343_8_gram12 : Tree 12 := .split 7 0x918454b181b4b1a481a4a894a174 4 7 (-87374122080699) box30343_8_gram13 box30343_8_gram14
private theorem box30343_8_gram12_checked : box30343_8_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box30343_8_gram12_run box30343_8_gram12_left_eq box30343_8_gram12_right_eq box30343_8_gram13_checked box30343_8_gram14_checked

def box30343_8_gram10 : Tree 12 := .split 15 0x74ba76a4ba7474ba64a964a8a9b4a8948794ba74a9b497b474baa9b8ba74 1 7 (-107262106927440) box30343_8_gram11 box30343_8_gram12
private theorem box30343_8_gram10_checked : box30343_8_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box30343_8_gram10_run box30343_8_gram10_left_eq box30343_8_gram10_right_eq box30343_8_gram11_checked box30343_8_gram12_checked

private def box30343_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram9_right.bind (run row30343Orientation.signs 18 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547153b7b39775b48794))).map Grid.toRows)
private def box30343_8_gram15_run0 : Option (Grid 12) := box30343_8_gram15_run0Rows.map Grid.ofRows
private theorem box30343_8_gram15_run0_eq : (box30343_8_gram9_right.bind (run row30343Orientation.signs 18 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547153b7b39775b48794)) = box30343_8_gram15_run0 := by decide +kernel

private theorem box30343_8_gram15_run : box30343_8_gram9_right.bind (run row30343Orientation.signs 18 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547153b7b39775b48794) = box30343_8_gram15_run0 :=
  box30343_8_gram15_run0_eq

private def box30343_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram15_run0 0 0 1 7 (-107262106927440) false).map Grid.toRows)
private def box30343_8_gram15_left : Option (Grid 12) := box30343_8_gram15_leftRows.map Grid.ofRows
private theorem box30343_8_gram15_left_eq : splitChild? row30343Orientation.signs box30343_8_gram15_run0 0 0 1 7 (-107262106927440) false = box30343_8_gram15_left := by decide +kernel

private def box30343_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram15_run0 0 0 1 7 (-107262106927440) true).map Grid.toRows)
private def box30343_8_gram15_right : Option (Grid 12) := box30343_8_gram15_rightRows.map Grid.ofRows
private theorem box30343_8_gram15_right_eq : splitChild? row30343Orientation.signs box30343_8_gram15_run0 0 0 1 7 (-107262106927440) true = box30343_8_gram15_right := by decide +kernel

private def box30343_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram15_left.bind (run row30343Orientation.signs 32 0x4085407585b475b45074708380735062809170914091547180617451754190414031319093b865a861a83197b38790a680a64385a9b497b487b4a5b485b475b4a1b481b471b4a8949184ba74b174a174b354b1546052a0b1a081547174517541a04190418031531043b865a831b753973197a9b4a8b497b4a5b495b485b475b4a1b481b471b49184ba74b1745074b154b0738073b3914081a97154714071745175417041619831b7b38797b487b475b4a1b481b471b49184ba74b174a174b1548073b39140815471745187b475b481b471b49184b174b1548073547174517541319787b475b481b4b17454717451754181b975b491b4b174b15454717541))).map Grid.toRows)
private def box30343_8_gram16_run0 : Option (Grid 12) := box30343_8_gram16_run0Rows.map Grid.ofRows
private theorem box30343_8_gram16_run0_eq : (box30343_8_gram15_left.bind (run row30343Orientation.signs 32 0x4085407585b475b45074708380735062809170914091547180617451754190414031319093b865a861a83197b38790a680a64385a9b497b487b4a5b485b475b4a1b481b471b4a8949184ba74b174a174b354b1546052a0b1a081547174517541a04190418031531043b865a831b753973197a9b4a8b497b4a5b495b485b475b4a1b481b471b49184ba74b1745074b154b0738073b3914081a97154714071745175417041619831b7b38797b487b475b4a1b481b471b49184ba74b174a174b1548073b39140815471745187b475b481b471b49184b174b1548073547174517541319787b475b481b4b17454717451754181b975b491b4b174b15454717541)) = box30343_8_gram16_run0 := by decide +kernel

private def box30343_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram16_run0.bind (run row30343Orientation.signs 32 0x4085407585b475b45074708380735062809170914091547180617451754190414031319093b865a861a83197b38790a680a64385a9b497b487b4a5b485b475b4a1b481b471b4a8949184ba74b174a174b354b1546052a0b1a081547174517541a04190418031531043b865a831b753973197a9b4a8b497b4a5b495b485b475b4a1b481b471b49184ba74b1745074b154b0738073b3914081a97154714071745175417041619831b7b38797b487b475b4a1b481b471b49184ba74b174a174))).map Grid.toRows)
private def box30343_8_gram16_run32 : Option (Grid 12) := box30343_8_gram16_run32Rows.map Grid.ofRows
private theorem box30343_8_gram16_run32_eq : (box30343_8_gram16_run0.bind (run row30343Orientation.signs 32 0x4085407585b475b45074708380735062809170914091547180617451754190414031319093b865a861a83197b38790a680a64385a9b497b487b4a5b485b475b4a1b481b471b4a8949184ba74b174a174b354b1546052a0b1a081547174517541a04190418031531043b865a831b753973197a9b4a8b497b4a5b495b485b475b4a1b481b471b49184ba74b1745074b154b0738073b3914081a97154714071745175417041619831b7b38797b487b475b4a1b481b471b49184ba74b174a174)) = box30343_8_gram16_run32 := by decide +kernel

private def box30343_8_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram16_run32.bind (run row30343Orientation.signs 32 0x4085407585b475b45074708380735062809170914091547180617451754190414031319093b865a861a83197b38790a680a64385a9b497b487b4a5b485b475b4a1b481b471b4a8949184ba74b174a174b354b1546052a0b1a081547174517541a04190418031531043b865a831b753973197a9b4a8b497b4a5b495b485b4))).map Grid.toRows)
private def box30343_8_gram16_run64 : Option (Grid 12) := box30343_8_gram16_run64Rows.map Grid.ofRows
private theorem box30343_8_gram16_run64_eq : (box30343_8_gram16_run32.bind (run row30343Orientation.signs 32 0x4085407585b475b45074708380735062809170914091547180617451754190414031319093b865a861a83197b38790a680a64385a9b497b487b4a5b485b475b4a1b481b471b4a8949184ba74b174a174b354b1546052a0b1a081547174517541a04190418031531043b865a831b753973197a9b4a8b497b4a5b495b485b4)) = box30343_8_gram16_run64 := by decide +kernel

private def box30343_8_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram16_run64.bind (run row30343Orientation.signs 31 0x4085407585b475b45074708380735062809170914091547180617451754190414031319093b865a861a83197b38790a680a64385a9b497b487b4a5b485b4))).map Grid.toRows)
private def box30343_8_gram16_run96 : Option (Grid 12) := box30343_8_gram16_run96Rows.map Grid.ofRows
private theorem box30343_8_gram16_run96_eq : (box30343_8_gram16_run64.bind (run row30343Orientation.signs 31 0x4085407585b475b45074708380735062809170914091547180617451754190414031319093b865a861a83197b38790a680a64385a9b497b487b4a5b485b4)) = box30343_8_gram16_run96 := by decide +kernel

private theorem box30343_8_gram16_run : box30343_8_gram15_left.bind (run row30343Orientation.signs 127 0x4085407585b475b45074708380735062809170914091547180617451754190414031319093b865a861a83197b38790a680a64385a9b497b487b4a5b485b475b4a1b481b471b4a8949184ba74b174a174b354b1546052a0b1a081547174517541a04190418031531043b865a831b753973197a9b4a8b497b4a5b495b485b475b4a1b481b471b49184ba74b1745074b154b0738073b3914081a97154714071745175417041619831b7b38797b487b475b4a1b481b471b49184ba74b174a174b1548073b39140815471745187b475b481b471b49184b174b1548073547174517541319787b475b481b4b17454717451754181b975b491b4b174b15454717541) = box30343_8_gram16_run96 :=
  run_from_eq row30343Orientation.signs 32 95 0x4085407585b475b45074708380735062809170914091547180617451754190414031319093b865a861a83197b38790a680a64385a9b497b487b4a5b485b475b4a1b481b471b4a8949184ba74b174a174b354b1546052a0b1a081547174517541a04190418031531043b865a831b753973197a9b4a8b497b4a5b495b485b475b4a1b481b471b49184ba74b1745074b154b0738073b3914081a97154714071745175417041619831b7b38797b487b475b4a1b481b471b49184ba74b174a174b1548073b39140815471745187b475b481b471b49184b174b1548073547174517541319787b475b481b4b17454717451754181b975b491b4b174b15454717541 box30343_8_gram16_run0_eq (run_from_eq row30343Orientation.signs 32 63 0x4085407585b475b45074708380735062809170914091547180617451754190414031319093b865a861a83197b38790a680a64385a9b497b487b4a5b485b475b4a1b481b471b4a8949184ba74b174a174b354b1546052a0b1a081547174517541a04190418031531043b865a831b753973197a9b4a8b497b4a5b495b485b475b4a1b481b471b49184ba74b1745074b154b0738073b3914081a97154714071745175417041619831b7b38797b487b475b4a1b481b471b49184ba74b174a174 box30343_8_gram16_run32_eq (run_from_eq row30343Orientation.signs 32 31 0x4085407585b475b45074708380735062809170914091547180617451754190414031319093b865a861a83197b38790a680a64385a9b497b487b4a5b485b475b4a1b481b471b4a8949184ba74b174a174b354b1546052a0b1a081547174517541a04190418031531043b865a831b753973197a9b4a8b497b4a5b495b485b4 box30343_8_gram16_run64_eq (box30343_8_gram16_run96_eq)))

def box30343_8_gram16 : Tree 12 := .close 127 0x4085407585b475b45074708380735062809170914091547180617451754190414031319093b865a861a83197b38790a680a64385a9b497b487b4a5b485b475b4a1b481b471b4a8949184ba74b174a174b354b1546052a0b1a081547174517541a04190418031531043b865a831b753973197a9b4a8b497b4a5b495b485b475b4a1b481b471b49184ba74b1745074b154b0738073b3914081a97154714071745175417041619831b7b38797b487b475b4a1b481b471b49184ba74b174a174b1548073b39140815471745187b475b481b471b49184b174b1548073547174517541319787b475b481b4b17454717451754181b975b491b4b174b15454717541
private theorem box30343_8_gram16_checked : box30343_8_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box30343_8_gram16_run (by decide +kernel)

private def box30343_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram15_right.bind (run row30343Orientation.signs 10 0x75b4547181b975b491b4b154547175b4b1745471))).map Grid.toRows)
private def box30343_8_gram17_run0 : Option (Grid 12) := box30343_8_gram17_run0Rows.map Grid.ofRows
private theorem box30343_8_gram17_run0_eq : (box30343_8_gram15_right.bind (run row30343Orientation.signs 10 0x75b4547181b975b491b4b154547175b4b1745471)) = box30343_8_gram17_run0 := by decide +kernel

private theorem box30343_8_gram17_run : box30343_8_gram15_right.bind (run row30343Orientation.signs 10 0x75b4547181b975b491b4b154547175b4b1745471) = box30343_8_gram17_run0 :=
  box30343_8_gram17_run0_eq

private def box30343_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram17_run0 0 0 4 7 (-46902970928445) false).map Grid.toRows)
private def box30343_8_gram17_left : Option (Grid 12) := box30343_8_gram17_leftRows.map Grid.ofRows
private theorem box30343_8_gram17_left_eq : splitChild? row30343Orientation.signs box30343_8_gram17_run0 0 0 4 7 (-46902970928445) false = box30343_8_gram17_left := by decide +kernel

private def box30343_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram17_run0 0 0 4 7 (-46902970928445) true).map Grid.toRows)
private def box30343_8_gram17_right : Option (Grid 12) := box30343_8_gram17_rightRows.map Grid.ofRows
private theorem box30343_8_gram17_right_eq : splitChild? row30343Orientation.signs box30343_8_gram17_run0 0 0 4 7 (-46902970928445) true = box30343_8_gram17_right := by decide +kernel

private def box30343_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram17_left.bind (run row30343Orientation.signs 27 0x408580754075709390838073906250626052547170515041403193b843b865a8b3973197b387a8b497b487b4a5b485b475b4ba745471))).map Grid.toRows)
private def box30343_8_gram18_run0 : Option (Grid 12) := box30343_8_gram18_run0Rows.map Grid.ofRows
private theorem box30343_8_gram18_run0_eq : (box30343_8_gram17_left.bind (run row30343Orientation.signs 27 0x408580754075709390838073906250626052547170515041403193b843b865a8b3973197b387a8b497b487b4a5b485b475b4ba745471)) = box30343_8_gram18_run0 := by decide +kernel

private theorem box30343_8_gram18_run : box30343_8_gram17_left.bind (run row30343Orientation.signs 27 0x408580754075709390838073906250626052547170515041403193b843b865a8b3973197b387a8b497b487b4a5b485b475b4ba745471) = box30343_8_gram18_run0 :=
  box30343_8_gram18_run0_eq

def box30343_8_gram18 : Tree 12 := .close 27 0x408580754075709390838073906250626052547170515041403193b843b865a8b3973197b387a8b497b487b4a5b485b475b4ba745471
private theorem box30343_8_gram18_checked : box30343_8_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box30343_8_gram18_run (by decide +kernel)

private def box30343_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram17_right.bind (run row30343Orientation.signs 30 0x108585b481b480b45084b1748054b0834083807340b15471b05170515041403143b8b3973197b38797b487b485b475b491b471b4b174b15454717541))).map Grid.toRows)
private def box30343_8_gram19_run0 : Option (Grid 12) := box30343_8_gram19_run0Rows.map Grid.ofRows
private theorem box30343_8_gram19_run0_eq : (box30343_8_gram17_right.bind (run row30343Orientation.signs 30 0x108585b481b480b45084b1748054b0834083807340b15471b05170515041403143b8b3973197b38797b487b485b475b491b471b4b174b15454717541)) = box30343_8_gram19_run0 := by decide +kernel

private theorem box30343_8_gram19_run : box30343_8_gram17_right.bind (run row30343Orientation.signs 30 0x108585b481b480b45084b1748054b0834083807340b15471b05170515041403143b8b3973197b38797b487b485b475b491b471b4b174b15454717541) = box30343_8_gram19_run0 :=
  box30343_8_gram19_run0_eq

def box30343_8_gram19 : Tree 12 := .close 30 0x108585b481b480b45084b1748054b0834083807340b15471b05170515041403143b8b3973197b38797b487b485b475b491b471b4b174b15454717541
private theorem box30343_8_gram19_checked : box30343_8_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box30343_8_gram19_run (by decide +kernel)

def box30343_8_gram17 : Tree 12 := .split 10 0x75b4547181b975b491b4b154547175b4b1745471 4 7 (-46902970928445) box30343_8_gram18 box30343_8_gram19
private theorem box30343_8_gram17_checked : box30343_8_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box30343_8_gram17_run box30343_8_gram17_left_eq box30343_8_gram17_right_eq box30343_8_gram18_checked box30343_8_gram19_checked

def box30343_8_gram15 : Tree 12 := .split 18 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547153b7b39775b48794 1 7 (-107262106927440) box30343_8_gram16 box30343_8_gram17
private theorem box30343_8_gram15_checked : box30343_8_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box30343_8_gram15_run box30343_8_gram15_left_eq box30343_8_gram15_right_eq box30343_8_gram16_checked box30343_8_gram17_checked

def box30343_8_gram9 : Tree 12 := .split 0 0x0 4 7 (-71574907458797) box30343_8_gram10 box30343_8_gram15
private theorem box30343_8_gram9_checked : box30343_8_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_8_gram9_run box30343_8_gram9_left_eq box30343_8_gram9_right_eq box30343_8_gram10_checked box30343_8_gram15_checked

def box30343_8_gram1 : Tree 12 := .split 0 0x0 1 7 (-135742488996698) box30343_8_gram2 box30343_8_gram9
theorem box30343_8_gram1_checked : box30343_8_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_8_gram1_run box30343_8_gram1_left_eq box30343_8_gram1_right_eq box30343_8_gram2_checked box30343_8_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

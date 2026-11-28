module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box11.Bounds

/-! # Gram checks for row 30343 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_11_gram1_run : box30343_11_gram0_left.bind (run row30343Orientation.signs 0 0x0) = box30343_11_gram0_left :=
  run_from_zero row30343Orientation.signs 0 box30343_11_gram0_left

private def box30343_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram0_left 0 0 1 7 (-136658324585018) false).map Grid.toRows)
private def box30343_11_gram1_left : Option (Grid 12) := box30343_11_gram1_leftRows.map Grid.ofRows
private theorem box30343_11_gram1_left_eq : splitChild? row30343Orientation.signs box30343_11_gram0_left 0 0 1 7 (-136658324585018) false = box30343_11_gram1_left := by decide +kernel

private def box30343_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram0_left 0 0 1 7 (-136658324585018) true).map Grid.toRows)
private def box30343_11_gram1_right : Option (Grid 12) := box30343_11_gram1_rightRows.map Grid.ofRows
private theorem box30343_11_gram1_right_eq : splitChild? row30343Orientation.signs box30343_11_gram0_left 0 0 1 7 (-136658324585018) true = box30343_11_gram1_right := by decide +kernel

private theorem box30343_11_gram2_run : box30343_11_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_11_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_11_gram1_left

private def box30343_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram1_left 0 0 4 7 (-72407424970673) false).map Grid.toRows)
private def box30343_11_gram2_left : Option (Grid 12) := box30343_11_gram2_leftRows.map Grid.ofRows
private theorem box30343_11_gram2_left_eq : splitChild? row30343Orientation.signs box30343_11_gram1_left 0 0 4 7 (-72407424970673) false = box30343_11_gram2_left := by decide +kernel

private def box30343_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram1_left 0 0 4 7 (-72407424970673) true).map Grid.toRows)
private def box30343_11_gram2_right : Option (Grid 12) := box30343_11_gram2_rightRows.map Grid.ofRows
private theorem box30343_11_gram2_right_eq : splitChild? row30343Orientation.signs box30343_11_gram1_left 0 0 4 7 (-72407424970673) true = box30343_11_gram2_right := by decide +kernel

private def box30343_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram2_left.bind (run row30343Orientation.signs 25 0x74baba747193547174ba76a491a4ba74a17474ba64a8a9b4a8948794ba7474ba64a9a9b497b4ba7474baa9b8439775b4ba74))).map Grid.toRows)
private def box30343_11_gram3_run0 : Option (Grid 12) := box30343_11_gram3_run0Rows.map Grid.ofRows
private theorem box30343_11_gram3_run0_eq : (box30343_11_gram2_left.bind (run row30343Orientation.signs 25 0x74baba747193547174ba76a491a4ba74a17474ba64a8a9b4a8948794ba7474ba64a9a9b497b4ba7474baa9b8439775b4ba74)) = box30343_11_gram3_run0 := by decide +kernel

private theorem box30343_11_gram3_run : box30343_11_gram2_left.bind (run row30343Orientation.signs 25 0x74baba747193547174ba76a491a4ba74a17474ba64a8a9b4a8948794ba7474ba64a9a9b497b4ba7474baa9b8439775b4ba74) = box30343_11_gram3_run0 :=
  box30343_11_gram3_run0_eq

private def box30343_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram3_run0 0 0 1 7 (-161714368876348) false).map Grid.toRows)
private def box30343_11_gram3_left : Option (Grid 12) := box30343_11_gram3_leftRows.map Grid.ofRows
private theorem box30343_11_gram3_left_eq : splitChild? row30343Orientation.signs box30343_11_gram3_run0 0 0 1 7 (-161714368876348) false = box30343_11_gram3_left := by decide +kernel

private def box30343_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram3_run0 0 0 1 7 (-161714368876348) true).map Grid.toRows)
private def box30343_11_gram3_right : Option (Grid 12) := box30343_11_gram3_rightRows.map Grid.ofRows
private theorem box30343_11_gram3_right_eq : splitChild? row30343Orientation.signs box30343_11_gram3_run0 0 0 1 7 (-161714368876348) true = box30343_11_gram3_right := by decide +kernel

private def box30343_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram3_left.bind (run row30343Orientation.signs 32 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b73197908742b69076a5b485b475b4a1b491a49084b2547254b15471936052b391425175415341a0417041543190318031403165a850a853b7a1b73197b38742b642a6a29672b5b295a9b497b487b4a5b495b485b475b4a1b481b491a4b694ba74b174b15475415341a041543174ba43b8b6a876a864a853b7a1b73197b38787b475b4a1b491a4a894ba74b154719354714071754153419531543174ba81b964a943b853b73197b38792a6a9b497b487b475b4a1b491a4ba74a174b15454717541))).map Grid.toRows)
private def box30343_11_gram4_run0 : Option (Grid 12) := box30343_11_gram4_run0Rows.map Grid.ofRows
private theorem box30343_11_gram4_run0_eq : (box30343_11_gram3_left.bind (run row30343Orientation.signs 32 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b73197908742b69076a5b485b475b4a1b491a49084b2547254b15471936052b391425175415341a0417041543190318031403165a850a853b7a1b73197b38742b642a6a29672b5b295a9b497b487b4a5b495b485b475b4a1b481b491a4b694ba74b174b15475415341a041543174ba43b8b6a876a864a853b7a1b73197b38787b475b4a1b491a4a894ba74b154719354714071754153419531543174ba81b964a943b853b73197b38792a6a9b497b487b475b4a1b491a4ba74a174b15454717541)) = box30343_11_gram4_run0 := by decide +kernel

private def box30343_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram4_run0.bind (run row30343Orientation.signs 32 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b73197908742b69076a5b485b475b4a1b491a49084b2547254b15471936052b391425175415341a0417041543190318031403165a850a853b7a1b73197b38742b642a6a29672b5b295a9b497b487b4a5b495b485b475b4a1b481b491a4b694ba74b174b15475415341a041543174ba43b8b6a876a864a853b7a1b73197b38787b4))).map Grid.toRows)
private def box30343_11_gram4_run32 : Option (Grid 12) := box30343_11_gram4_run32Rows.map Grid.ofRows
private theorem box30343_11_gram4_run32_eq : (box30343_11_gram4_run0.bind (run row30343Orientation.signs 32 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b73197908742b69076a5b485b475b4a1b491a49084b2547254b15471936052b391425175415341a0417041543190318031403165a850a853b7a1b73197b38742b642a6a29672b5b295a9b497b487b4a5b495b485b475b4a1b481b491a4b694ba74b174b15475415341a041543174ba43b8b6a876a864a853b7a1b73197b38787b4)) = box30343_11_gram4_run32 := by decide +kernel

private def box30343_11_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram4_run32.bind (run row30343Orientation.signs 32 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b73197908742b69076a5b485b475b4a1b491a49084b2547254b15471936052b391425175415341a0417041543190318031403165a850a853b7a1b73197b38742b6))).map Grid.toRows)
private def box30343_11_gram4_run64 : Option (Grid 12) := box30343_11_gram4_run64Rows.map Grid.ofRows
private theorem box30343_11_gram4_run64_eq : (box30343_11_gram4_run32.bind (run row30343Orientation.signs 32 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b73197908742b69076a5b485b475b4a1b491a49084b2547254b15471936052b391425175415341a0417041543190318031403165a850a853b7a1b73197b38742b6)) = box30343_11_gram4_run64 := by decide +kernel

private def box30343_11_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram4_run64.bind (run row30343Orientation.signs 32 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b7))).map Grid.toRows)
private def box30343_11_gram4_run96 : Option (Grid 12) := box30343_11_gram4_run96Rows.map Grid.ofRows
private theorem box30343_11_gram4_run96_eq : (box30343_11_gram4_run64.bind (run row30343Orientation.signs 32 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b7)) = box30343_11_gram4_run96 := by decide +kernel

private def box30343_11_gram4_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram4_run96.bind (run row30343Orientation.signs 26 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b7))).map Grid.toRows)
private def box30343_11_gram4_run128 : Option (Grid 12) := box30343_11_gram4_run128Rows.map Grid.ofRows
private theorem box30343_11_gram4_run128_eq : (box30343_11_gram4_run96.bind (run row30343Orientation.signs 26 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b7)) = box30343_11_gram4_run128 := by decide +kernel

private theorem box30343_11_gram4_run : box30343_11_gram3_left.bind (run row30343Orientation.signs 154 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b73197908742b69076a5b485b475b4a1b491a49084b2547254b15471936052b391425175415341a0417041543190318031403165a850a853b7a1b73197b38742b642a6a29672b5b295a9b497b487b4a5b495b485b475b4a1b481b491a4b694ba74b174b15475415341a041543174ba43b8b6a876a864a853b7a1b73197b38787b475b4a1b491a4a894ba74b154719354714071754153419531543174ba81b964a943b853b73197b38792a6a9b497b487b475b4a1b491a4ba74a174b15454717541) = box30343_11_gram4_run128 :=
  run_from_eq row30343Orientation.signs 32 122 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b73197908742b69076a5b485b475b4a1b491a49084b2547254b15471936052b391425175415341a0417041543190318031403165a850a853b7a1b73197b38742b642a6a29672b5b295a9b497b487b4a5b495b485b475b4a1b481b491a4b694ba74b174b15475415341a041543174ba43b8b6a876a864a853b7a1b73197b38787b475b4a1b491a4a894ba74b154719354714071754153419531543174ba81b964a943b853b73197b38792a6a9b497b487b475b4a1b491a4ba74a174b15454717541 box30343_11_gram4_run0_eq (run_from_eq row30343Orientation.signs 32 90 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b73197908742b69076a5b485b475b4a1b491a49084b2547254b15471936052b391425175415341a0417041543190318031403165a850a853b7a1b73197b38742b642a6a29672b5b295a9b497b487b4a5b495b485b475b4a1b481b491a4b694ba74b174b15475415341a041543174ba43b8b6a876a864a853b7a1b73197b38787b4 box30343_11_gram4_run32_eq (run_from_eq row30343Orientation.signs 32 58 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b73197908742b69076a5b485b475b4a1b491a49084b2547254b15471936052b391425175415341a0417041543190318031403165a850a853b7a1b73197b38742b6 box30343_11_gram4_run64_eq (run_from_eq row30343Orientation.signs 32 26 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b7 box30343_11_gram4_run96_eq (box30343_11_gram4_run128_eq))))

def box30343_11_gram4 : Tree 12 := .close 154 0xa986a9b4ba54a5828652821082ba21ba65a8b2a8a1b7a296a285a5b485b4a1b481b4b254b154543192708210421021ba43b853b731978097908742b690a6a29675b4a1b481b471b491a4b174b2547254b15471936052b39170914071425175415341a04154314031927043b865a850a853b7a1b73197908742b69076a5b485b475b4a1b491a49084b2547254b15471936052b391425175415341a0417041543190318031403165a850a853b7a1b73197b38742b642a6a29672b5b295a9b497b487b4a5b495b485b475b4a1b481b491a4b694ba74b174b15475415341a041543174ba43b8b6a876a864a853b7a1b73197b38787b475b4a1b491a4a894ba74b154719354714071754153419531543174ba81b964a943b853b73197b38792a6a9b497b487b475b4a1b491a4ba74a174b15454717541
private theorem box30343_11_gram4_checked : box30343_11_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box30343_11_gram4_run (by decide +kernel)

private def box30343_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram3_right.bind (run row30343Orientation.signs 32 0x65a8508742b6a5b475b4547185b475b4b2545471425142b675b454714296b29595b475b481a4a894b694a394a174547164a9b6a876a864a892a6a9b487b475b4a894958454717041))).map Grid.toRows)
private def box30343_11_gram5_run0 : Option (Grid 12) := box30343_11_gram5_run0Rows.map Grid.ofRows
private theorem box30343_11_gram5_run0_eq : (box30343_11_gram3_right.bind (run row30343Orientation.signs 32 0x65a8508742b6a5b475b4547185b475b4b2545471425142b675b454714296b29595b475b481a4a894b694a394a174547164a9b6a876a864a892a6a9b487b475b4a894958454717041)) = box30343_11_gram5_run0 := by decide +kernel

private def box30343_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram5_run0.bind (run row30343Orientation.signs 4 0x65a8508742b6a5b4))).map Grid.toRows)
private def box30343_11_gram5_run32 : Option (Grid 12) := box30343_11_gram5_run32Rows.map Grid.ofRows
private theorem box30343_11_gram5_run32_eq : (box30343_11_gram5_run0.bind (run row30343Orientation.signs 4 0x65a8508742b6a5b4)) = box30343_11_gram5_run32 := by decide +kernel

private theorem box30343_11_gram5_run : box30343_11_gram3_right.bind (run row30343Orientation.signs 36 0x65a8508742b6a5b475b4547185b475b4b2545471425142b675b454714296b29595b475b481a4a894b694a394a174547164a9b6a876a864a892a6a9b487b475b4a894958454717041) = box30343_11_gram5_run32 :=
  run_from_eq row30343Orientation.signs 32 4 0x65a8508742b6a5b475b4547185b475b4b2545471425142b675b454714296b29595b475b481a4a894b694a394a174547164a9b6a876a864a892a6a9b487b475b4a894958454717041 box30343_11_gram5_run0_eq (box30343_11_gram5_run32_eq)

private def box30343_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram5_run32 0 0 4 7 (-86881512829669) false).map Grid.toRows)
private def box30343_11_gram5_left : Option (Grid 12) := box30343_11_gram5_leftRows.map Grid.ofRows
private theorem box30343_11_gram5_left_eq : splitChild? row30343Orientation.signs box30343_11_gram5_run32 0 0 4 7 (-86881512829669) false = box30343_11_gram5_left := by decide +kernel

private def box30343_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram5_run32 0 0 4 7 (-86881512829669) true).map Grid.toRows)
private def box30343_11_gram5_right : Option (Grid 12) := box30343_11_gram5_rightRows.map Grid.ofRows
private theorem box30343_11_gram5_right_eq : splitChild? row30343Orientation.signs box30343_11_gram5_run32 0 0 4 7 (-86881512829669) true = box30343_11_gram5_right := by decide +kernel

private def box30343_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram5_left.bind (run row30343Orientation.signs 32 0x908790a680a6708697b487b460b4b694b054b083a073a0634053b0625062605263915471403174ba86a964a961a993b863b843b8b6a876a865a864a861a8a3b753b7b3a73197b387a387608750878076a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b254b1545062605254717041))).map Grid.toRows)
private def box30343_11_gram6_run0 : Option (Grid 12) := box30343_11_gram6_run0Rows.map Grid.ofRows
private theorem box30343_11_gram6_run0_eq : (box30343_11_gram5_left.bind (run row30343Orientation.signs 32 0x908790a680a6708697b487b460b4b694b054b083a073a0634053b0625062605263915471403174ba86a964a961a993b863b843b8b6a876a865a864a861a8a3b753b7b3a73197b387a387608750878076a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b254b1545062605254717041)) = box30343_11_gram6_run0 := by decide +kernel

private def box30343_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram6_run0.bind (run row30343Orientation.signs 27 0x908790a680a6708697b487b460b4b694b054b083a073a0634053b0625062605263915471403174ba86a964a961a993b863b843b8b6a8))).map Grid.toRows)
private def box30343_11_gram6_run32 : Option (Grid 12) := box30343_11_gram6_run32Rows.map Grid.ofRows
private theorem box30343_11_gram6_run32_eq : (box30343_11_gram6_run0.bind (run row30343Orientation.signs 27 0x908790a680a6708697b487b460b4b694b054b083a073a0634053b0625062605263915471403174ba86a964a961a993b863b843b8b6a8)) = box30343_11_gram6_run32 := by decide +kernel

private theorem box30343_11_gram6_run : box30343_11_gram5_left.bind (run row30343Orientation.signs 59 0x908790a680a6708697b487b460b4b694b054b083a073a0634053b0625062605263915471403174ba86a964a961a993b863b843b8b6a876a865a864a861a8a3b753b7b3a73197b387a387608750878076a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b254b1545062605254717041) = box30343_11_gram6_run32 :=
  run_from_eq row30343Orientation.signs 32 27 0x908790a680a6708697b487b460b4b694b054b083a073a0634053b0625062605263915471403174ba86a964a961a993b863b843b8b6a876a865a864a861a8a3b753b7b3a73197b387a387608750878076a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b254b1545062605254717041 box30343_11_gram6_run0_eq (box30343_11_gram6_run32_eq)

def box30343_11_gram6 : Tree 12 := .close 59 0x908790a680a6708697b487b460b4b694b054b083a073a0634053b0625062605263915471403174ba86a964a961a993b863b843b8b6a876a865a864a861a8a3b753b7b3a73197b387a387608750878076a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b254b1545062605254717041
private theorem box30343_11_gram6_checked : box30343_11_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box30343_11_gram6_run (by decide +kernel)

private def box30343_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram5_right.bind (run row30343Orientation.signs 32 0x10988097908790a680a6708681b491a4b15480736073a06360526391a08154717541a04186b961a9a3b893b863b8b6a876a865a861a831b7b38750878076a9b4a8b497b487b4a5b485b475b4a1b481b491a461a4ba74b174a174b154506260525471407175417041))).map Grid.toRows)
private def box30343_11_gram7_run0 : Option (Grid 12) := box30343_11_gram7_run0Rows.map Grid.ofRows
private theorem box30343_11_gram7_run0_eq : (box30343_11_gram5_right.bind (run row30343Orientation.signs 32 0x10988097908790a680a6708681b491a4b15480736073a06360526391a08154717541a04186b961a9a3b893b863b8b6a876a865a861a831b7b38750878076a9b4a8b497b487b4a5b485b475b4a1b481b491a461a4ba74b174a174b154506260525471407175417041)) = box30343_11_gram7_run0 := by decide +kernel

private def box30343_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram7_run0.bind (run row30343Orientation.signs 20 0x10988097908790a680a6708681b491a4b15480736073a06360526391a08154717541a04186b961a9))).map Grid.toRows)
private def box30343_11_gram7_run32 : Option (Grid 12) := box30343_11_gram7_run32Rows.map Grid.ofRows
private theorem box30343_11_gram7_run32_eq : (box30343_11_gram7_run0.bind (run row30343Orientation.signs 20 0x10988097908790a680a6708681b491a4b15480736073a06360526391a08154717541a04186b961a9)) = box30343_11_gram7_run32 := by decide +kernel

private theorem box30343_11_gram7_run : box30343_11_gram5_right.bind (run row30343Orientation.signs 52 0x10988097908790a680a6708681b491a4b15480736073a06360526391a08154717541a04186b961a9a3b893b863b8b6a876a865a861a831b7b38750878076a9b4a8b497b487b4a5b485b475b4a1b481b491a461a4ba74b174a174b154506260525471407175417041) = box30343_11_gram7_run32 :=
  run_from_eq row30343Orientation.signs 32 20 0x10988097908790a680a6708681b491a4b15480736073a06360526391a08154717541a04186b961a9a3b893b863b8b6a876a865a861a831b7b38750878076a9b4a8b497b487b4a5b485b475b4a1b481b491a461a4ba74b174a174b154506260525471407175417041 box30343_11_gram7_run0_eq (box30343_11_gram7_run32_eq)

def box30343_11_gram7 : Tree 12 := .close 52 0x10988097908790a680a6708681b491a4b15480736073a06360526391a08154717541a04186b961a9a3b893b863b8b6a876a865a861a831b7b38750878076a9b4a8b497b487b4a5b485b475b4a1b481b491a461a4ba74b174a174b154506260525471407175417041
private theorem box30343_11_gram7_checked : box30343_11_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box30343_11_gram7_run (by decide +kernel)

def box30343_11_gram5 : Tree 12 := .split 36 0x65a8508742b6a5b475b4547185b475b4b2545471425142b675b454714296b29595b475b481a4a894b694a394a174547164a9b6a876a864a892a6a9b487b475b4a894958454717041 4 7 (-86881512829669) box30343_11_gram6 box30343_11_gram7
private theorem box30343_11_gram5_checked : box30343_11_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box30343_11_gram5_run box30343_11_gram5_left_eq box30343_11_gram5_right_eq box30343_11_gram6_checked box30343_11_gram7_checked

def box30343_11_gram3 : Tree 12 := .split 25 0x74baba747193547174ba76a491a4ba74a17474ba64a8a9b4a8948794ba7474ba64a9a9b497b4ba7474baa9b8439775b4ba74 1 7 (-161714368876348) box30343_11_gram4 box30343_11_gram5
private theorem box30343_11_gram3_checked : box30343_11_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_11_gram3_run box30343_11_gram3_left_eq box30343_11_gram3_right_eq box30343_11_gram4_checked box30343_11_gram5_checked

private def box30343_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram2_right.bind (run row30343Orientation.signs 13 0x75b454b17541b15454b1b15454b1b15454b1b15454b18794b174))).map Grid.toRows)
private def box30343_11_gram8_run0 : Option (Grid 12) := box30343_11_gram8_run0Rows.map Grid.ofRows
private theorem box30343_11_gram8_run0_eq : (box30343_11_gram2_right.bind (run row30343Orientation.signs 13 0x75b454b17541b15454b1b15454b1b15454b1b15454b18794b174)) = box30343_11_gram8_run0 := by decide +kernel

private theorem box30343_11_gram8_run : box30343_11_gram2_right.bind (run row30343Orientation.signs 13 0x75b454b17541b15454b1b15454b1b15454b1b15454b18794b174) = box30343_11_gram8_run0 :=
  box30343_11_gram8_run0_eq

private def box30343_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram8_run0 0 0 1 7 (-163102433932868) false).map Grid.toRows)
private def box30343_11_gram8_left : Option (Grid 12) := box30343_11_gram8_leftRows.map Grid.ofRows
private theorem box30343_11_gram8_left_eq : splitChild? row30343Orientation.signs box30343_11_gram8_run0 0 0 1 7 (-163102433932868) false = box30343_11_gram8_left := by decide +kernel

private def box30343_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram8_run0 0 0 1 7 (-163102433932868) true).map Grid.toRows)
private def box30343_11_gram8_right : Option (Grid 12) := box30343_11_gram8_rightRows.map Grid.ofRows
private theorem box30343_11_gram8_right_eq : splitChild? row30343Orientation.signs box30343_11_gram8_run0 0 0 1 7 (-163102433932868) true = box30343_11_gram8_right := by decide +kernel

private def box30343_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram8_left.bind (run row30343Orientation.signs 14 0x534143b854b753b731b7b397b38797b487b475b4b174547174517541))).map Grid.toRows)
private def box30343_11_gram9_run0 : Option (Grid 12) := box30343_11_gram9_run0Rows.map Grid.ofRows
private theorem box30343_11_gram9_run0_eq : (box30343_11_gram8_left.bind (run row30343Orientation.signs 14 0x534143b854b753b731b7b397b38797b487b475b4b174547174517541)) = box30343_11_gram9_run0 := by decide +kernel

private theorem box30343_11_gram9_run : box30343_11_gram8_left.bind (run row30343Orientation.signs 14 0x534143b854b753b731b7b397b38797b487b475b4b174547174517541) = box30343_11_gram9_run0 :=
  box30343_11_gram9_run0_eq

def box30343_11_gram9 : Tree 12 := .close 14 0x534143b854b753b731b7b397b38797b487b475b4b174547174517541
private theorem box30343_11_gram9_checked : box30343_11_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box30343_11_gram9_run (by decide +kernel)

private def box30343_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram8_right.bind (run row30343Orientation.signs 11 0x754154b754717451754175b454717451754175b45471))).map Grid.toRows)
private def box30343_11_gram10_run0 : Option (Grid 12) := box30343_11_gram10_run0Rows.map Grid.ofRows
private theorem box30343_11_gram10_run0_eq : (box30343_11_gram8_right.bind (run row30343Orientation.signs 11 0x754154b754717451754175b454717451754175b45471)) = box30343_11_gram10_run0 := by decide +kernel

private theorem box30343_11_gram10_run : box30343_11_gram8_right.bind (run row30343Orientation.signs 11 0x754154b754717451754175b454717451754175b45471) = box30343_11_gram10_run0 :=
  box30343_11_gram10_run0_eq

def box30343_11_gram10 : Tree 12 := .close 11 0x754154b754717451754175b454717451754175b45471
private theorem box30343_11_gram10_checked : box30343_11_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box30343_11_gram10_run (by decide +kernel)

def box30343_11_gram8 : Tree 12 := .split 13 0x75b454b17541b15454b1b15454b1b15454b1b15454b18794b174 1 7 (-163102433932868) box30343_11_gram9 box30343_11_gram10
private theorem box30343_11_gram8_checked : box30343_11_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box30343_11_gram8_run box30343_11_gram8_left_eq box30343_11_gram8_right_eq box30343_11_gram9_checked box30343_11_gram10_checked

def box30343_11_gram2 : Tree 12 := .split 0 0x0 4 7 (-72407424970673) box30343_11_gram3 box30343_11_gram8
private theorem box30343_11_gram2_checked : box30343_11_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_11_gram2_run box30343_11_gram2_left_eq box30343_11_gram2_right_eq box30343_11_gram3_checked box30343_11_gram8_checked

private theorem box30343_11_gram11_run : box30343_11_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_11_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_11_gram1_right

private def box30343_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram1_right 0 0 4 7 (-72407424970673) false).map Grid.toRows)
private def box30343_11_gram11_left : Option (Grid 12) := box30343_11_gram11_leftRows.map Grid.ofRows
private theorem box30343_11_gram11_left_eq : splitChild? row30343Orientation.signs box30343_11_gram1_right 0 0 4 7 (-72407424970673) false = box30343_11_gram11_left := by decide +kernel

private def box30343_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram1_right 0 0 4 7 (-72407424970673) true).map Grid.toRows)
private def box30343_11_gram11_right : Option (Grid 12) := box30343_11_gram11_rightRows.map Grid.ofRows
private theorem box30343_11_gram11_right_eq : splitChild? row30343Orientation.signs box30343_11_gram1_right 0 0 4 7 (-72407424970673) true = box30343_11_gram11_right := by decide +kernel

private def box30343_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram11_left.bind (run row30343Orientation.signs 16 0x74baba7474baba7474ba7694ba7474ba64a9a9b4ba7474baa9b84397ba74b374))).map Grid.toRows)
private def box30343_11_gram12_run0 : Option (Grid 12) := box30343_11_gram12_run0Rows.map Grid.ofRows
private theorem box30343_11_gram12_run0_eq : (box30343_11_gram11_left.bind (run row30343Orientation.signs 16 0x74baba7474baba7474ba7694ba7474ba64a9a9b4ba7474baa9b84397ba74b374)) = box30343_11_gram12_run0 := by decide +kernel

private theorem box30343_11_gram12_run : box30343_11_gram11_left.bind (run row30343Orientation.signs 16 0x74baba7474baba7474ba7694ba7474ba64a9a9b4ba7474baa9b84397ba74b374) = box30343_11_gram12_run0 :=
  box30343_11_gram12_run0_eq

private def box30343_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram12_run0 0 0 1 7 (-110214215237168) false).map Grid.toRows)
private def box30343_11_gram12_left : Option (Grid 12) := box30343_11_gram12_leftRows.map Grid.ofRows
private theorem box30343_11_gram12_left_eq : splitChild? row30343Orientation.signs box30343_11_gram12_run0 0 0 1 7 (-110214215237168) false = box30343_11_gram12_left := by decide +kernel

private def box30343_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram12_run0 0 0 1 7 (-110214215237168) true).map Grid.toRows)
private def box30343_11_gram12_right : Option (Grid 12) := box30343_11_gram12_rightRows.map Grid.ofRows
private theorem box30343_11_gram12_right_eq : splitChild? row30343Orientation.signs box30343_11_gram12_run0 0 0 1 7 (-110214215237168) true = box30343_11_gram12_right := by decide +kernel

private def box30343_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram12_left.bind (run row30343Orientation.signs 32 0x539742b695b475b4b254547142b675b4b254547142b675b4b2545471425142b675b4b254547175b4547142b6b29595b475b4547153b7429675b4547175b4b6945471425174ba64a943b8b6a864a892a6a9b497b475b495a4a894ba74547174baa9b4a5b475b4ba745471))).map Grid.toRows)
private def box30343_11_gram13_run0 : Option (Grid 12) := box30343_11_gram13_run0Rows.map Grid.ofRows
private theorem box30343_11_gram13_run0_eq : (box30343_11_gram12_left.bind (run row30343Orientation.signs 32 0x539742b695b475b4b254547142b675b4b254547142b675b4b2545471425142b675b4b254547175b4547142b6b29595b475b4547153b7429675b4547175b4b6945471425174ba64a943b8b6a864a892a6a9b497b475b495a4a894ba74547174baa9b4a5b475b4ba745471)) = box30343_11_gram13_run0 := by decide +kernel

private def box30343_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram13_run0.bind (run row30343Orientation.signs 21 0x539742b695b475b4b254547142b675b4b254547142b675b4b2545471425142b675b4b254547175b45471))).map Grid.toRows)
private def box30343_11_gram13_run32 : Option (Grid 12) := box30343_11_gram13_run32Rows.map Grid.ofRows
private theorem box30343_11_gram13_run32_eq : (box30343_11_gram13_run0.bind (run row30343Orientation.signs 21 0x539742b695b475b4b254547142b675b4b254547142b675b4b2545471425142b675b4b254547175b45471)) = box30343_11_gram13_run32 := by decide +kernel

private theorem box30343_11_gram13_run : box30343_11_gram12_left.bind (run row30343Orientation.signs 53 0x539742b695b475b4b254547142b675b4b254547142b675b4b2545471425142b675b4b254547175b4547142b6b29595b475b4547153b7429675b4547175b4b6945471425174ba64a943b8b6a864a892a6a9b497b475b495a4a894ba74547174baa9b4a5b475b4ba745471) = box30343_11_gram13_run32 :=
  run_from_eq row30343Orientation.signs 32 21 0x539742b695b475b4b254547142b675b4b254547142b675b4b2545471425142b675b4b254547175b4547142b6b29595b475b4547153b7429675b4547175b4b6945471425174ba64a943b8b6a864a892a6a9b497b475b495a4a894ba74547174baa9b4a5b475b4ba745471 box30343_11_gram13_run0_eq (box30343_11_gram13_run32_eq)

private def box30343_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram13_run32 0 0 4 7 (-86881512829669) false).map Grid.toRows)
private def box30343_11_gram13_left : Option (Grid 12) := box30343_11_gram13_leftRows.map Grid.ofRows
private theorem box30343_11_gram13_left_eq : splitChild? row30343Orientation.signs box30343_11_gram13_run32 0 0 4 7 (-86881512829669) false = box30343_11_gram13_left := by decide +kernel

private def box30343_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram13_run32 0 0 4 7 (-86881512829669) true).map Grid.toRows)
private def box30343_11_gram13_right : Option (Grid 12) := box30343_11_gram13_rightRows.map Grid.ofRows
private theorem box30343_11_gram13_right_eq : splitChild? row30343Orientation.signs box30343_11_gram13_run32 0 0 4 7 (-86881512829669) true = box30343_11_gram13_right := by decide +kernel

private def box30343_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram13_left.bind (run row30343Orientation.signs 32 0x726472547293726342535342547142312130321074ba21ba64a993b863b843b876a853b73197b387a2b6a296a9b497b487b475b4b1a491a48794ba74b174a1743254))).map Grid.toRows)
private def box30343_11_gram14_run0 : Option (Grid 12) := box30343_11_gram14_run0Rows.map Grid.ofRows
private theorem box30343_11_gram14_run0_eq : (box30343_11_gram13_left.bind (run row30343Orientation.signs 32 0x726472547293726342535342547142312130321074ba21ba64a993b863b843b876a853b73197b387a2b6a296a9b497b487b475b4b1a491a48794ba74b174a1743254)) = box30343_11_gram14_run0 := by decide +kernel

private def box30343_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram14_run0.bind (run row30343Orientation.signs 1 0x7264))).map Grid.toRows)
private def box30343_11_gram14_run32 : Option (Grid 12) := box30343_11_gram14_run32Rows.map Grid.ofRows
private theorem box30343_11_gram14_run32_eq : (box30343_11_gram14_run0.bind (run row30343Orientation.signs 1 0x7264)) = box30343_11_gram14_run32 := by decide +kernel

private theorem box30343_11_gram14_run : box30343_11_gram13_left.bind (run row30343Orientation.signs 33 0x726472547293726342535342547142312130321074ba21ba64a993b863b843b876a853b73197b387a2b6a296a9b497b487b475b4b1a491a48794ba74b174a1743254) = box30343_11_gram14_run32 :=
  run_from_eq row30343Orientation.signs 32 1 0x726472547293726342535342547142312130321074ba21ba64a993b863b843b876a853b73197b387a2b6a296a9b497b487b475b4b1a491a48794ba74b174a1743254 box30343_11_gram14_run0_eq (box30343_11_gram14_run32_eq)

def box30343_11_gram14 : Tree 12 := .close 33 0x726472547293726342535342547142312130321074ba21ba64a993b863b843b876a853b73197b387a2b6a296a9b497b487b475b4b1a491a48794ba74b174a1743254
private theorem box30343_11_gram14_checked : box30343_11_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box30343_11_gram14_run (by decide +kernel)

private def box30343_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram13_right.bind (run row30343Orientation.signs 32 0x71547583548343525342547142312130321085ba21ba43b853b731b73197b3879387a2b642b6a296a9b497b487b4a5b475b491a48794ba74b174a174b2543254b15454714251))).map Grid.toRows)
private def box30343_11_gram15_run0 : Option (Grid 12) := box30343_11_gram15_run0Rows.map Grid.ofRows
private theorem box30343_11_gram15_run0_eq : (box30343_11_gram13_right.bind (run row30343Orientation.signs 32 0x71547583548343525342547142312130321085ba21ba43b853b731b73197b3879387a2b642b6a296a9b497b487b4a5b475b491a48794ba74b174a174b2543254b15454714251)) = box30343_11_gram15_run0 := by decide +kernel

private def box30343_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram15_run0.bind (run row30343Orientation.signs 3 0x715475835483))).map Grid.toRows)
private def box30343_11_gram15_run32 : Option (Grid 12) := box30343_11_gram15_run32Rows.map Grid.ofRows
private theorem box30343_11_gram15_run32_eq : (box30343_11_gram15_run0.bind (run row30343Orientation.signs 3 0x715475835483)) = box30343_11_gram15_run32 := by decide +kernel

private theorem box30343_11_gram15_run : box30343_11_gram13_right.bind (run row30343Orientation.signs 35 0x71547583548343525342547142312130321085ba21ba43b853b731b73197b3879387a2b642b6a296a9b497b487b4a5b475b491a48794ba74b174a174b2543254b15454714251) = box30343_11_gram15_run32 :=
  run_from_eq row30343Orientation.signs 32 3 0x71547583548343525342547142312130321085ba21ba43b853b731b73197b3879387a2b642b6a296a9b497b487b4a5b475b491a48794ba74b174a174b2543254b15454714251 box30343_11_gram15_run0_eq (box30343_11_gram15_run32_eq)

def box30343_11_gram15 : Tree 12 := .close 35 0x71547583548343525342547142312130321085ba21ba43b853b731b73197b3879387a2b642b6a296a9b497b487b4a5b475b491a48794ba74b174a174b2543254b15454714251
private theorem box30343_11_gram15_checked : box30343_11_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box30343_11_gram15_run (by decide +kernel)

def box30343_11_gram13 : Tree 12 := .split 53 0x539742b695b475b4b254547142b675b4b254547142b675b4b2545471425142b675b4b254547175b4547142b6b29595b475b4547153b7429675b4547175b4b6945471425174ba64a943b8b6a864a892a6a9b497b475b495a4a894ba74547174baa9b4a5b475b4ba745471 4 7 (-86881512829669) box30343_11_gram14 box30343_11_gram15
private theorem box30343_11_gram13_checked : box30343_11_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box30343_11_gram13_run box30343_11_gram13_left_eq box30343_11_gram13_right_eq box30343_11_gram14_checked box30343_11_gram15_checked

private def box30343_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram12_right.bind (run row30343Orientation.signs 9 0xa8949184a9b481b481a4a894a174b0737041))).map Grid.toRows)
private def box30343_11_gram16_run0 : Option (Grid 12) := box30343_11_gram16_run0Rows.map Grid.ofRows
private theorem box30343_11_gram16_run0_eq : (box30343_11_gram12_right.bind (run row30343Orientation.signs 9 0xa8949184a9b481b481a4a894a174b0737041)) = box30343_11_gram16_run0 := by decide +kernel

private theorem box30343_11_gram16_run : box30343_11_gram12_right.bind (run row30343Orientation.signs 9 0xa8949184a9b481b481a4a894a174b0737041) = box30343_11_gram16_run0 :=
  box30343_11_gram16_run0_eq

private def box30343_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram16_run0 0 0 4 7 (-86881512829669) false).map Grid.toRows)
private def box30343_11_gram16_left : Option (Grid 12) := box30343_11_gram16_leftRows.map Grid.ofRows
private theorem box30343_11_gram16_left_eq : splitChild? row30343Orientation.signs box30343_11_gram16_run0 0 0 4 7 (-86881512829669) false = box30343_11_gram16_left := by decide +kernel

private def box30343_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram16_run0 0 0 4 7 (-86881512829669) true).map Grid.toRows)
private def box30343_11_gram16_right : Option (Grid 12) := box30343_11_gram16_rightRows.map Grid.ofRows
private theorem box30343_11_gram16_right_eq : splitChild? row30343Orientation.signs box30343_11_gram16_run0 0 0 4 7 (-86881512829669) true = box30343_11_gram16_right := by decide +kernel

private def box30343_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram16_left.bind (run row30343Orientation.signs 32 0x40535062605254b15041403143b865a853b73197b38787b4a5b460b4a894b694ba74b174b04354b1403174ba86a964a993b843b864a83197b387a9b4a8b497b487b475b48794ba74b174))).map Grid.toRows)
private def box30343_11_gram17_run0 : Option (Grid 12) := box30343_11_gram17_run0Rows.map Grid.ofRows
private theorem box30343_11_gram17_run0_eq : (box30343_11_gram16_left.bind (run row30343Orientation.signs 32 0x40535062605254b15041403143b865a853b73197b38787b4a5b460b4a894b694ba74b174b04354b1403174ba86a964a993b843b864a83197b387a9b4a8b497b487b475b48794ba74b174)) = box30343_11_gram17_run0 := by decide +kernel

private def box30343_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram17_run0.bind (run row30343Orientation.signs 5 0x40535062605254b15041))).map Grid.toRows)
private def box30343_11_gram17_run32 : Option (Grid 12) := box30343_11_gram17_run32Rows.map Grid.ofRows
private theorem box30343_11_gram17_run32_eq : (box30343_11_gram17_run0.bind (run row30343Orientation.signs 5 0x40535062605254b15041)) = box30343_11_gram17_run32 := by decide +kernel

private theorem box30343_11_gram17_run : box30343_11_gram16_left.bind (run row30343Orientation.signs 37 0x40535062605254b15041403143b865a853b73197b38787b4a5b460b4a894b694ba74b174b04354b1403174ba86a964a993b843b864a83197b387a9b4a8b497b487b475b48794ba74b174) = box30343_11_gram17_run32 :=
  run_from_eq row30343Orientation.signs 32 5 0x40535062605254b15041403143b865a853b73197b38787b4a5b460b4a894b694ba74b174b04354b1403174ba86a964a993b843b864a83197b387a9b4a8b497b487b475b48794ba74b174 box30343_11_gram17_run0_eq (box30343_11_gram17_run32_eq)

def box30343_11_gram17 : Tree 12 := .close 37 0x40535062605254b15041403143b865a853b73197b38787b4a5b460b4a894b694ba74b174b04354b1403174ba86a964a993b843b864a83197b387a9b4a8b497b487b475b48794ba74b174
private theorem box30343_11_gram17_checked : box30343_11_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box30343_11_gram17_run (by decide +kernel)

private def box30343_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram16_right.bind (run row30343Orientation.signs 26 0x605265a8a5b460b4a894b694b04350435471403164a943b864a853b731b73197b3879387a9b497b487b475b4b1a48794ba745471))).map Grid.toRows)
private def box30343_11_gram18_run0 : Option (Grid 12) := box30343_11_gram18_run0Rows.map Grid.ofRows
private theorem box30343_11_gram18_run0_eq : (box30343_11_gram16_right.bind (run row30343Orientation.signs 26 0x605265a8a5b460b4a894b694b04350435471403164a943b864a853b731b73197b3879387a9b497b487b475b4b1a48794ba745471)) = box30343_11_gram18_run0 := by decide +kernel

private theorem box30343_11_gram18_run : box30343_11_gram16_right.bind (run row30343Orientation.signs 26 0x605265a8a5b460b4a894b694b04350435471403164a943b864a853b731b73197b3879387a9b497b487b475b4b1a48794ba745471) = box30343_11_gram18_run0 :=
  box30343_11_gram18_run0_eq

def box30343_11_gram18 : Tree 12 := .close 26 0x605265a8a5b460b4a894b694b04350435471403164a943b864a853b731b73197b3879387a9b497b487b475b4b1a48794ba745471
private theorem box30343_11_gram18_checked : box30343_11_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box30343_11_gram18_run (by decide +kernel)

def box30343_11_gram16 : Tree 12 := .split 9 0xa8949184a9b481b481a4a894a174b0737041 4 7 (-86881512829669) box30343_11_gram17 box30343_11_gram18
private theorem box30343_11_gram16_checked : box30343_11_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box30343_11_gram16_run box30343_11_gram16_left_eq box30343_11_gram16_right_eq box30343_11_gram17_checked box30343_11_gram18_checked

def box30343_11_gram12 : Tree 12 := .split 16 0x74baba7474baba7474ba7694ba7474ba64a9a9b4ba7474baa9b84397ba74b374 1 7 (-110214215237168) box30343_11_gram13 box30343_11_gram16
private theorem box30343_11_gram12_checked : box30343_11_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box30343_11_gram12_run box30343_11_gram12_left_eq box30343_11_gram12_right_eq box30343_11_gram13_checked box30343_11_gram16_checked

private def box30343_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram11_right.bind (run row30343Orientation.signs 12 0x75b4547153b775b4547175b480735471b38787b475b48794))).map Grid.toRows)
private def box30343_11_gram19_run0 : Option (Grid 12) := box30343_11_gram19_run0Rows.map Grid.ofRows
private theorem box30343_11_gram19_run0_eq : (box30343_11_gram11_right.bind (run row30343Orientation.signs 12 0x75b4547153b775b4547175b480735471b38787b475b48794)) = box30343_11_gram19_run0 := by decide +kernel

private theorem box30343_11_gram19_run : box30343_11_gram11_right.bind (run row30343Orientation.signs 12 0x75b4547153b775b4547175b480735471b38787b475b48794) = box30343_11_gram19_run0 :=
  box30343_11_gram19_run0_eq

private def box30343_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram19_run0 0 0 1 7 (-110214215237168) false).map Grid.toRows)
private def box30343_11_gram19_left : Option (Grid 12) := box30343_11_gram19_leftRows.map Grid.ofRows
private theorem box30343_11_gram19_left_eq : splitChild? row30343Orientation.signs box30343_11_gram19_run0 0 0 1 7 (-110214215237168) false = box30343_11_gram19_left := by decide +kernel

private def box30343_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram19_run0 0 0 1 7 (-110214215237168) true).map Grid.toRows)
private def box30343_11_gram19_right : Option (Grid 12) := box30343_11_gram19_rightRows.map Grid.ofRows
private theorem box30343_11_gram19_right_eq : splitChild? row30343Orientation.signs box30343_11_gram19_run0 0 0 1 7 (-110214215237168) true = box30343_11_gram19_right := by decide +kernel

private def box30343_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram19_left.bind (run row30343Orientation.signs 15 0x81b975b491b4b1545471754175b4547175b4547175b4b174547140717541))).map Grid.toRows)
private def box30343_11_gram20_run0 : Option (Grid 12) := box30343_11_gram20_run0Rows.map Grid.ofRows
private theorem box30343_11_gram20_run0_eq : (box30343_11_gram19_left.bind (run row30343Orientation.signs 15 0x81b975b491b4b1545471754175b4547175b4547175b4b174547140717541)) = box30343_11_gram20_run0 := by decide +kernel

private theorem box30343_11_gram20_run : box30343_11_gram19_left.bind (run row30343Orientation.signs 15 0x81b975b491b4b1545471754175b4547175b4547175b4b174547140717541) = box30343_11_gram20_run0 :=
  box30343_11_gram20_run0_eq

private def box30343_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram20_run0 0 0 4 7 (-48951697687886) false).map Grid.toRows)
private def box30343_11_gram20_left : Option (Grid 12) := box30343_11_gram20_leftRows.map Grid.ofRows
private theorem box30343_11_gram20_left_eq : splitChild? row30343Orientation.signs box30343_11_gram20_run0 0 0 4 7 (-48951697687886) false = box30343_11_gram20_left := by decide +kernel

private def box30343_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram20_run0 0 0 4 7 (-48951697687886) true).map Grid.toRows)
private def box30343_11_gram20_right : Option (Grid 12) := box30343_11_gram20_rightRows.map Grid.ofRows
private theorem box30343_11_gram20_right_eq : splitChild? row30343Orientation.signs box30343_11_gram20_run0 0 0 4 7 (-48951697687886) true = box30343_11_gram20_right := by decide +kernel

private def box30343_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram20_left.bind (run row30343Orientation.signs 32 0xa096907470836052a0914091a0814081904165a8508790a680a6a9b4a5b485b475b4a1b481b4b1547083807350626052a0b1a081408154717541a041803165a831b73197b3875087a985a8b497b487b4a5b495b485b475b4a1b491b481b4ba74b174a174b154b07354717041))).map Grid.toRows)
private def box30343_11_gram21_run0 : Option (Grid 12) := box30343_11_gram21_run0Rows.map Grid.ofRows
private theorem box30343_11_gram21_run0_eq : (box30343_11_gram20_left.bind (run row30343Orientation.signs 32 0xa096907470836052a0914091a0814081904165a8508790a680a6a9b4a5b485b475b4a1b481b4b1547083807350626052a0b1a081408154717541a041803165a831b73197b3875087a985a8b497b487b4a5b495b485b475b4a1b491b481b4ba74b174a174b154b07354717041)) = box30343_11_gram21_run0 := by decide +kernel

private def box30343_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram21_run0.bind (run row30343Orientation.signs 22 0xa096907470836052a0914091a0814081904165a8508790a680a6a9b4a5b485b475b4a1b481b4b15470838073))).map Grid.toRows)
private def box30343_11_gram21_run32 : Option (Grid 12) := box30343_11_gram21_run32Rows.map Grid.ofRows
private theorem box30343_11_gram21_run32_eq : (box30343_11_gram21_run0.bind (run row30343Orientation.signs 22 0xa096907470836052a0914091a0814081904165a8508790a680a6a9b4a5b485b475b4a1b481b4b15470838073)) = box30343_11_gram21_run32 := by decide +kernel

private theorem box30343_11_gram21_run : box30343_11_gram20_left.bind (run row30343Orientation.signs 54 0xa096907470836052a0914091a0814081904165a8508790a680a6a9b4a5b485b475b4a1b481b4b1547083807350626052a0b1a081408154717541a041803165a831b73197b3875087a985a8b497b487b4a5b495b485b475b4a1b491b481b4ba74b174a174b154b07354717041) = box30343_11_gram21_run32 :=
  run_from_eq row30343Orientation.signs 32 22 0xa096907470836052a0914091a0814081904165a8508790a680a6a9b4a5b485b475b4a1b481b4b1547083807350626052a0b1a081408154717541a041803165a831b73197b3875087a985a8b497b487b4a5b495b485b475b4a1b491b481b4ba74b174a174b154b07354717041 box30343_11_gram21_run0_eq (box30343_11_gram21_run32_eq)

def box30343_11_gram21 : Tree 12 := .close 54 0xa096907470836052a0914091a0814081904165a8508790a680a6a9b4a5b485b475b4a1b481b4b1547083807350626052a0b1a081408154717541a041803165a831b73197b3875087a985a8b497b487b4a5b495b485b475b4a1b491b481b4ba74b174a174b154b07354717041
private theorem box30343_11_gram21_checked : box30343_11_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box30343_11_gram21_run (by decide +kernel)

private def box30343_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram20_right.bind (run row30343Orientation.signs 3 0x754154b77541))).map Grid.toRows)
private def box30343_11_gram22_run0 : Option (Grid 12) := box30343_11_gram22_run0Rows.map Grid.ofRows
private theorem box30343_11_gram22_run0_eq : (box30343_11_gram20_right.bind (run row30343Orientation.signs 3 0x754154b77541)) = box30343_11_gram22_run0 := by decide +kernel

private theorem box30343_11_gram22_run : box30343_11_gram20_right.bind (run row30343Orientation.signs 3 0x754154b77541) = box30343_11_gram22_run0 :=
  box30343_11_gram22_run0_eq

def box30343_11_gram22 : Tree 12 := .close 3 0x754154b77541
private theorem box30343_11_gram22_checked : box30343_11_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box30343_11_gram22_run (by decide +kernel)

def box30343_11_gram20 : Tree 12 := .split 15 0x81b975b491b4b1545471754175b4547175b4547175b4b174547140717541 4 7 (-48951697687886) box30343_11_gram21 box30343_11_gram22
private theorem box30343_11_gram20_checked : box30343_11_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box30343_11_gram20_run box30343_11_gram20_left_eq box30343_11_gram20_right_eq box30343_11_gram21_checked box30343_11_gram22_checked

private def box30343_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram19_right.bind (run row30343Orientation.signs 13 0x75b4547181b7539795b475b4b154547175b4547175b495845471))).map Grid.toRows)
private def box30343_11_gram23_run0 : Option (Grid 12) := box30343_11_gram23_run0Rows.map Grid.ofRows
private theorem box30343_11_gram23_run0_eq : (box30343_11_gram19_right.bind (run row30343Orientation.signs 13 0x75b4547181b7539795b475b4b154547175b4547175b495845471)) = box30343_11_gram23_run0 := by decide +kernel

private theorem box30343_11_gram23_run : box30343_11_gram19_right.bind (run row30343Orientation.signs 13 0x75b4547181b7539795b475b4b154547175b4547175b495845471) = box30343_11_gram23_run0 :=
  box30343_11_gram23_run0_eq

private def box30343_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram23_run0 0 0 4 7 (-48951697687886) false).map Grid.toRows)
private def box30343_11_gram23_left : Option (Grid 12) := box30343_11_gram23_leftRows.map Grid.ofRows
private theorem box30343_11_gram23_left_eq : splitChild? row30343Orientation.signs box30343_11_gram23_run0 0 0 4 7 (-48951697687886) false = box30343_11_gram23_left := by decide +kernel

private def box30343_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram23_run0 0 0 4 7 (-48951697687886) true).map Grid.toRows)
private def box30343_11_gram23_right : Option (Grid 12) := box30343_11_gram23_rightRows.map Grid.ofRows
private theorem box30343_11_gram23_right_eq : splitChild? row30343Orientation.signs box30343_11_gram23_run0 0 0 4 7 (-48951697687886) true = box30343_11_gram23_right := by decide +kernel

private def box30343_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram23_left.bind (run row30343Orientation.signs 32 0x807380617051613081b45043506260525041403163b843b8b6a865a861a8539781973197b387a8b497b487b4a5b495b485b475b491b481b461a4ba74b174a174b1545471))).map Grid.toRows)
private def box30343_11_gram24_run0 : Option (Grid 12) := box30343_11_gram24_run0Rows.map Grid.ofRows
private theorem box30343_11_gram24_run0_eq : (box30343_11_gram23_left.bind (run row30343Orientation.signs 32 0x807380617051613081b45043506260525041403163b843b8b6a865a861a8539781973197b387a8b497b487b4a5b495b485b475b491b481b461a4ba74b174a174b1545471)) = box30343_11_gram24_run0 := by decide +kernel

private def box30343_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram24_run0.bind (run row30343Orientation.signs 2 0x80738061))).map Grid.toRows)
private def box30343_11_gram24_run32 : Option (Grid 12) := box30343_11_gram24_run32Rows.map Grid.ofRows
private theorem box30343_11_gram24_run32_eq : (box30343_11_gram24_run0.bind (run row30343Orientation.signs 2 0x80738061)) = box30343_11_gram24_run32 := by decide +kernel

private theorem box30343_11_gram24_run : box30343_11_gram23_left.bind (run row30343Orientation.signs 34 0x807380617051613081b45043506260525041403163b843b8b6a865a861a8539781973197b387a8b497b487b4a5b495b485b475b491b481b461a4ba74b174a174b1545471) = box30343_11_gram24_run32 :=
  run_from_eq row30343Orientation.signs 32 2 0x807380617051613081b45043506260525041403163b843b8b6a865a861a8539781973197b387a8b497b487b4a5b495b485b475b491b481b461a4ba74b174a174b1545471 box30343_11_gram24_run0_eq (box30343_11_gram24_run32_eq)

def box30343_11_gram24 : Tree 12 := .close 34 0x807380617051613081b45043506260525041403163b843b8b6a865a861a8539781973197b387a8b497b487b4a5b495b485b475b491b481b461a4ba74b174a174b1545471
private theorem box30343_11_gram24_checked : box30343_11_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box30343_11_gram24_run (by decide +kernel)

private def box30343_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram23_right.bind (run row30343Orientation.signs 27 0x87535310319785b475b471b49184b15450435471403193b843b8b39753973197b387538797b487b485b475b491b481b4b174b1545471))).map Grid.toRows)
private def box30343_11_gram25_run0 : Option (Grid 12) := box30343_11_gram25_run0Rows.map Grid.ofRows
private theorem box30343_11_gram25_run0_eq : (box30343_11_gram23_right.bind (run row30343Orientation.signs 27 0x87535310319785b475b471b49184b15450435471403193b843b8b39753973197b387538797b487b485b475b491b481b4b174b1545471)) = box30343_11_gram25_run0 := by decide +kernel

private theorem box30343_11_gram25_run : box30343_11_gram23_right.bind (run row30343Orientation.signs 27 0x87535310319785b475b471b49184b15450435471403193b843b8b39753973197b387538797b487b485b475b491b481b4b174b1545471) = box30343_11_gram25_run0 :=
  box30343_11_gram25_run0_eq

def box30343_11_gram25 : Tree 12 := .close 27 0x87535310319785b475b471b49184b15450435471403193b843b8b39753973197b387538797b487b485b475b491b481b4b174b1545471
private theorem box30343_11_gram25_checked : box30343_11_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box30343_11_gram25_run (by decide +kernel)

def box30343_11_gram23 : Tree 12 := .split 13 0x75b4547181b7539795b475b4b154547175b4547175b495845471 4 7 (-48951697687886) box30343_11_gram24 box30343_11_gram25
private theorem box30343_11_gram23_checked : box30343_11_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box30343_11_gram23_run box30343_11_gram23_left_eq box30343_11_gram23_right_eq box30343_11_gram24_checked box30343_11_gram25_checked

def box30343_11_gram19 : Tree 12 := .split 12 0x75b4547153b775b4547175b480735471b38787b475b48794 1 7 (-110214215237168) box30343_11_gram20 box30343_11_gram23
private theorem box30343_11_gram19_checked : box30343_11_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box30343_11_gram19_run box30343_11_gram19_left_eq box30343_11_gram19_right_eq box30343_11_gram20_checked box30343_11_gram23_checked

def box30343_11_gram11 : Tree 12 := .split 0 0x0 4 7 (-72407424970673) box30343_11_gram12 box30343_11_gram19
private theorem box30343_11_gram11_checked : box30343_11_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_11_gram11_run box30343_11_gram11_left_eq box30343_11_gram11_right_eq box30343_11_gram12_checked box30343_11_gram19_checked

def box30343_11_gram1 : Tree 12 := .split 0 0x0 1 7 (-136658324585018) box30343_11_gram2 box30343_11_gram11
theorem box30343_11_gram1_checked : box30343_11_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_11_gram1_run box30343_11_gram1_left_eq box30343_11_gram1_right_eq box30343_11_gram2_checked box30343_11_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

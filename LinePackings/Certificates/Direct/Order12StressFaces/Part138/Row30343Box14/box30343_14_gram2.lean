module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box14.Bounds

/-! # Gram checks for row 30343 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_14_gram2_run : box30343_14_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_14_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_14_gram1_left

private def box30343_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram1_left 0 0 4 7 (-73149055251517) false).map Grid.toRows)
private def box30343_14_gram2_left : Option (Grid 12) := box30343_14_gram2_leftRows.map Grid.ofRows
private theorem box30343_14_gram2_left_eq : splitChild? row30343Orientation.signs box30343_14_gram1_left 0 0 4 7 (-73149055251517) false = box30343_14_gram2_left := by decide +kernel

private def box30343_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram1_left 0 0 4 7 (-73149055251517) true).map Grid.toRows)
private def box30343_14_gram2_right : Option (Grid 12) := box30343_14_gram2_rightRows.map Grid.ofRows
private theorem box30343_14_gram2_right_eq : splitChild? row30343Orientation.signs box30343_14_gram1_left 0 0 4 7 (-73149055251517) true = box30343_14_gram2_right := by decide +kernel

private def box30343_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram2_left.bind (run row30343Orientation.signs 25 0x74baba74719374baa9b497b476a491a4ba74a17474ba64a964a8a894ba7474baa9b4ba74547174baa9b84397a8b475b4ba74))).map Grid.toRows)
private def box30343_14_gram3_run0 : Option (Grid 12) := box30343_14_gram3_run0Rows.map Grid.ofRows
private theorem box30343_14_gram3_run0_eq : (box30343_14_gram2_left.bind (run row30343Orientation.signs 25 0x74baba74719374baa9b497b476a491a4ba74a17474ba64a964a8a894ba7474baa9b4ba74547174baa9b84397a8b475b4ba74)) = box30343_14_gram3_run0 := by decide +kernel

private theorem box30343_14_gram3_run : box30343_14_gram2_left.bind (run row30343Orientation.signs 25 0x74baba74719374baa9b497b476a491a4ba74a17474ba64a964a8a894ba7474baa9b4ba74547174baa9b84397a8b475b4ba74) = box30343_14_gram3_run0 :=
  box30343_14_gram3_run0_eq

private def box30343_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram3_run0 0 0 1 7 (-160513158733510) false).map Grid.toRows)
private def box30343_14_gram3_left : Option (Grid 12) := box30343_14_gram3_leftRows.map Grid.ofRows
private theorem box30343_14_gram3_left_eq : splitChild? row30343Orientation.signs box30343_14_gram3_run0 0 0 1 7 (-160513158733510) false = box30343_14_gram3_left := by decide +kernel

private def box30343_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram3_run0 0 0 1 7 (-160513158733510) true).map Grid.toRows)
private def box30343_14_gram3_right : Option (Grid 12) := box30343_14_gram3_rightRows.map Grid.ofRows
private theorem box30343_14_gram3_right_eq : splitChild? row30343Orientation.signs box30343_14_gram3_run0 0 0 1 7 (-160513158733510) true = box30343_14_gram3_right := by decide +kernel

private def box30343_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram3_left.bind (run row30343Orientation.signs 32 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4b254b1547193709154717541a1b73197908742b675b4a1b491a4b254b154719354717541a1b7809742b675b4a1b491a4b15471935471907142517541a1b775b4a1b491a4b15471935471a1b775b4a1b491a4b154719354717541b295a9b497b487b495b475b4a1b491a4a894b694a394ba74b1547193547175414230721074ba64a943b8b6a876a864a8a1b7b38792a6a9b487b475b491a4a8949084ba74a174b1547193957154717541704174baa9b475b491a4ba74a1748043547140717541))).map Grid.toRows)
private def box30343_14_gram4_run0 : Option (Grid 12) := box30343_14_gram4_run0Rows.map Grid.ofRows
private theorem box30343_14_gram4_run0_eq : (box30343_14_gram3_left.bind (run row30343Orientation.signs 32 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4b254b1547193709154717541a1b73197908742b675b4a1b491a4b254b154719354717541a1b7809742b675b4a1b491a4b15471935471907142517541a1b775b4a1b491a4b15471935471a1b775b4a1b491a4b154719354717541b295a9b497b487b495b475b4a1b491a4a894b694a394ba74b1547193547175414230721074ba64a943b8b6a876a864a8a1b7b38792a6a9b487b475b491a4a8949084ba74a174b1547193957154717541704174baa9b475b491a4ba74a1748043547140717541)) = box30343_14_gram4_run0 := by decide +kernel

private def box30343_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram4_run0.bind (run row30343Orientation.signs 32 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4b254b1547193709154717541a1b73197908742b675b4a1b491a4b254b154719354717541a1b7809742b675b4a1b491a4b15471935471907142517541a1b775b4a1b491a4b15471935471a1b775b4a1b491a4b154719354717541b295a9b497b487b495b475b4a1b491a4a894b694a394ba74b1547193547175414230721074ba))).map Grid.toRows)
private def box30343_14_gram4_run32 : Option (Grid 12) := box30343_14_gram4_run32Rows.map Grid.ofRows
private theorem box30343_14_gram4_run32_eq : (box30343_14_gram4_run0.bind (run row30343Orientation.signs 32 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4b254b1547193709154717541a1b73197908742b675b4a1b491a4b254b154719354717541a1b7809742b675b4a1b491a4b15471935471907142517541a1b775b4a1b491a4b15471935471a1b775b4a1b491a4b154719354717541b295a9b497b487b495b475b4a1b491a4a894b694a394ba74b1547193547175414230721074ba)) = box30343_14_gram4_run32 := by decide +kernel

private def box30343_14_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram4_run32.bind (run row30343Orientation.signs 32 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4b254b1547193709154717541a1b73197908742b675b4a1b491a4b254b154719354717541a1b7809742b675b4a1b491a4b15471935471907142517541a1b775b4))).map Grid.toRows)
private def box30343_14_gram4_run64 : Option (Grid 12) := box30343_14_gram4_run64Rows.map Grid.ofRows
private theorem box30343_14_gram4_run64_eq : (box30343_14_gram4_run32.bind (run row30343Orientation.signs 32 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4b254b1547193709154717541a1b73197908742b675b4a1b491a4b254b154719354717541a1b7809742b675b4a1b491a4b15471935471907142517541a1b775b4)) = box30343_14_gram4_run64 := by decide +kernel

private def box30343_14_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram4_run64.bind (run row30343Orientation.signs 32 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4))).map Grid.toRows)
private def box30343_14_gram4_run96 : Option (Grid 12) := box30343_14_gram4_run96Rows.map Grid.ofRows
private theorem box30343_14_gram4_run96_eq : (box30343_14_gram4_run64.bind (run row30343Orientation.signs 32 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4)) = box30343_14_gram4_run96 := by decide +kernel

private def box30343_14_gram4_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram4_run96.bind (run row30343Orientation.signs 1 0xa1b7))).map Grid.toRows)
private def box30343_14_gram4_run128 : Option (Grid 12) := box30343_14_gram4_run128Rows.map Grid.ofRows
private theorem box30343_14_gram4_run128_eq : (box30343_14_gram4_run96.bind (run row30343Orientation.signs 1 0xa1b7)) = box30343_14_gram4_run128 := by decide +kernel

private theorem box30343_14_gram4_run : box30343_14_gram3_left.bind (run row30343Orientation.signs 129 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4b254b1547193709154717541a1b73197908742b675b4a1b491a4b254b154719354717541a1b7809742b675b4a1b491a4b15471935471907142517541a1b775b4a1b491a4b15471935471a1b775b4a1b491a4b154719354717541b295a9b497b487b495b475b4a1b491a4a894b694a394ba74b1547193547175414230721074ba64a943b8b6a876a864a8a1b7b38792a6a9b487b475b491a4a8949084ba74a174b1547193957154717541704174baa9b475b491a4ba74a1748043547140717541) = box30343_14_gram4_run128 :=
  run_from_eq row30343Orientation.signs 32 97 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4b254b1547193709154717541a1b73197908742b675b4a1b491a4b254b154719354717541a1b7809742b675b4a1b491a4b15471935471907142517541a1b775b4a1b491a4b15471935471a1b775b4a1b491a4b154719354717541b295a9b497b487b495b475b4a1b491a4a894b694a394ba74b1547193547175414230721074ba64a943b8b6a876a864a8a1b7b38792a6a9b487b475b491a4a8949084ba74a174b1547193957154717541704174baa9b475b491a4ba74a1748043547140717541 box30343_14_gram4_run0_eq (run_from_eq row30343Orientation.signs 32 65 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4b254b1547193709154717541a1b73197908742b675b4a1b491a4b254b154719354717541a1b7809742b675b4a1b491a4b15471935471907142517541a1b775b4a1b491a4b15471935471a1b775b4a1b491a4b154719354717541b295a9b497b487b495b475b4a1b491a4a894b694a394ba74b1547193547175414230721074ba box30343_14_gram4_run32_eq (run_from_eq row30343Orientation.signs 32 33 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4b254b1547193709154717541a1b73197908742b675b4a1b491a4b254b154719354717541a1b7809742b675b4a1b491a4b15471935471907142517541a1b775b4 box30343_14_gram4_run64_eq (run_from_eq row30343Orientation.signs 32 1 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4 box30343_14_gram4_run96_eq (box30343_14_gram4_run128_eq))))

private def box30343_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram4_run128 0 0 4 7 (-86311399983385) false).map Grid.toRows)
private def box30343_14_gram4_left : Option (Grid 12) := box30343_14_gram4_leftRows.map Grid.ofRows
private theorem box30343_14_gram4_left_eq : splitChild? row30343Orientation.signs box30343_14_gram4_run128 0 0 4 7 (-86311399983385) false = box30343_14_gram4_left := by decide +kernel

private def box30343_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram4_run128 0 0 4 7 (-86311399983385) true).map Grid.toRows)
private def box30343_14_gram4_right : Option (Grid 12) := box30343_14_gram4_rightRows.map Grid.ofRows
private theorem box30343_14_gram4_right_eq : splitChild? row30343Orientation.signs box30343_14_gram4_run128 0 0 4 7 (-86311399983385) true = box30343_14_gram4_right := by decide +kernel

private def box30343_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram4_left.bind (run row30343Orientation.signs 32 0xa065a5b465b460b4ba74b654a58265825062605250415431403182a085ba74ba82ba50ba86a964a943b8b6a865a8b0a853b7b3a7319780976097b387a387a0879087a296b2a5a9b4a8b497b487b4a5b485b475b491a4ba74a174b074a0745471b0717541a041403192708210))).map Grid.toRows)
private def box30343_14_gram5_run0 : Option (Grid 12) := box30343_14_gram5_run0Rows.map Grid.ofRows
private theorem box30343_14_gram5_run0_eq : (box30343_14_gram4_left.bind (run row30343Orientation.signs 32 0xa065a5b465b460b4ba74b654a58265825062605250415431403182a085ba74ba82ba50ba86a964a943b8b6a865a8b0a853b7b3a7319780976097b387a387a0879087a296b2a5a9b4a8b497b487b4a5b485b475b491a4ba74a174b074a0745471b0717541a041403192708210)) = box30343_14_gram5_run0 := by decide +kernel

private def box30343_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram5_run0.bind (run row30343Orientation.signs 22 0xa065a5b465b460b4ba74b654a58265825062605250415431403182a085ba74ba82ba50ba86a964a943b8b6a8))).map Grid.toRows)
private def box30343_14_gram5_run32 : Option (Grid 12) := box30343_14_gram5_run32Rows.map Grid.ofRows
private theorem box30343_14_gram5_run32_eq : (box30343_14_gram5_run0.bind (run row30343Orientation.signs 22 0xa065a5b465b460b4ba74b654a58265825062605250415431403182a085ba74ba82ba50ba86a964a943b8b6a8)) = box30343_14_gram5_run32 := by decide +kernel

private theorem box30343_14_gram5_run : box30343_14_gram4_left.bind (run row30343Orientation.signs 54 0xa065a5b465b460b4ba74b654a58265825062605250415431403182a085ba74ba82ba50ba86a964a943b8b6a865a8b0a853b7b3a7319780976097b387a387a0879087a296b2a5a9b4a8b497b487b4a5b485b475b491a4ba74a174b074a0745471b0717541a041403192708210) = box30343_14_gram5_run32 :=
  run_from_eq row30343Orientation.signs 32 22 0xa065a5b465b460b4ba74b654a58265825062605250415431403182a085ba74ba82ba50ba86a964a943b8b6a865a8b0a853b7b3a7319780976097b387a387a0879087a296b2a5a9b4a8b497b487b4a5b485b475b491a4ba74a174b074a0745471b0717541a041403192708210 box30343_14_gram5_run0_eq (box30343_14_gram5_run32_eq)

def box30343_14_gram5 : Tree 12 := .close 54 0xa065a5b465b460b4ba74b654a58265825062605250415431403182a085ba74ba82ba50ba86a964a943b8b6a865a8b0a853b7b3a7319780976097b387a387a0879087a296b2a5a9b4a8b497b487b4a5b485b475b491a4ba74a174b074a0745471b0717541a041403192708210
private theorem box30343_14_gram5_checked : box30343_14_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box30343_14_gram5_run (by decide +kernel)

private def box30343_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram4_right.bind (run row30343Orientation.signs 10 0x7541543154b753b775b471b4b374547175415341))).map Grid.toRows)
private def box30343_14_gram6_run0 : Option (Grid 12) := box30343_14_gram6_run0Rows.map Grid.ofRows
private theorem box30343_14_gram6_run0_eq : (box30343_14_gram4_right.bind (run row30343Orientation.signs 10 0x7541543154b753b775b471b4b374547175415341)) = box30343_14_gram6_run0 := by decide +kernel

private theorem box30343_14_gram6_run : box30343_14_gram4_right.bind (run row30343Orientation.signs 10 0x7541543154b753b775b471b4b374547175415341) = box30343_14_gram6_run0 :=
  box30343_14_gram6_run0_eq

def box30343_14_gram6 : Tree 12 := .close 10 0x7541543154b753b775b471b4b374547175415341
private theorem box30343_14_gram6_checked : box30343_14_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram6_run (by decide +kernel)

def box30343_14_gram4 : Tree 12 := .split 129 0xa1b79087a29675b47254b15471937091547190714071425175419270908742b675b481b491a4b174b254725471937091547142517541a1b7908742b675b4a1b491a4b254b1547193709154717541a1b73197908742b675b4a1b491a4b254b154719354717541a1b7809742b675b4a1b491a4b15471935471907142517541a1b775b4a1b491a4b15471935471a1b775b4a1b491a4b154719354717541b295a9b497b487b495b475b4a1b491a4a894b694a394ba74b1547193547175414230721074ba64a943b8b6a876a864a8a1b7b38792a6a9b487b475b491a4a8949084ba74a174b1547193957154717541704174baa9b475b491a4ba74a1748043547140717541 4 7 (-86311399983385) box30343_14_gram5 box30343_14_gram6
private theorem box30343_14_gram4_checked : box30343_14_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box30343_14_gram4_run box30343_14_gram4_left_eq box30343_14_gram4_right_eq box30343_14_gram5_checked box30343_14_gram6_checked

private def box30343_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram3_right.bind (run row30343Orientation.signs 32 0x75b4547175b4547175b4547175b4547175b45471403174ba64a943b8b6a864a83197b38742b5b29587b495b475b491a4a894b694a394ba74547174ba92a6a9b475b481a4ba74a174547174ba64a964a875b4a894ba7495715471))).map Grid.toRows)
private def box30343_14_gram7_run0 : Option (Grid 12) := box30343_14_gram7_run0Rows.map Grid.ofRows
private theorem box30343_14_gram7_run0_eq : (box30343_14_gram3_right.bind (run row30343Orientation.signs 32 0x75b4547175b4547175b4547175b4547175b45471403174ba64a943b8b6a864a83197b38742b5b29587b495b475b491a4a894b694a394ba74547174ba92a6a9b475b481a4ba74a174547174ba64a964a875b4a894ba7495715471)) = box30343_14_gram7_run0 := by decide +kernel

private def box30343_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram7_run0.bind (run row30343Orientation.signs 13 0x75b4547175b4547175b4547175b4547175b45471403174ba64a9))).map Grid.toRows)
private def box30343_14_gram7_run32 : Option (Grid 12) := box30343_14_gram7_run32Rows.map Grid.ofRows
private theorem box30343_14_gram7_run32_eq : (box30343_14_gram7_run0.bind (run row30343Orientation.signs 13 0x75b4547175b4547175b4547175b4547175b45471403174ba64a9)) = box30343_14_gram7_run32 := by decide +kernel

private theorem box30343_14_gram7_run : box30343_14_gram3_right.bind (run row30343Orientation.signs 45 0x75b4547175b4547175b4547175b4547175b45471403174ba64a943b8b6a864a83197b38742b5b29587b495b475b491a4a894b694a394ba74547174ba92a6a9b475b481a4ba74a174547174ba64a964a875b4a894ba7495715471) = box30343_14_gram7_run32 :=
  run_from_eq row30343Orientation.signs 32 13 0x75b4547175b4547175b4547175b4547175b45471403174ba64a943b8b6a864a83197b38742b5b29587b495b475b491a4a894b694a394ba74547174ba92a6a9b475b481a4ba74a174547174ba64a964a875b4a894ba7495715471 box30343_14_gram7_run0_eq (box30343_14_gram7_run32_eq)

private def box30343_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram7_run32 0 0 4 7 (-86311399983385) false).map Grid.toRows)
private def box30343_14_gram7_left : Option (Grid 12) := box30343_14_gram7_leftRows.map Grid.ofRows
private theorem box30343_14_gram7_left_eq : splitChild? row30343Orientation.signs box30343_14_gram7_run32 0 0 4 7 (-86311399983385) false = box30343_14_gram7_left := by decide +kernel

private def box30343_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram7_run32 0 0 4 7 (-86311399983385) true).map Grid.toRows)
private def box30343_14_gram7_right : Option (Grid 12) := box30343_14_gram7_rightRows.map Grid.ofRows
private theorem box30343_14_gram7_right_eq : splitChild? row30343Orientation.signs box30343_14_gram7_run32 0 0 4 7 (-86311399983385) true = box30343_14_gram7_right := by decide +kernel

private def box30343_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram7_left.bind (run row30343Orientation.signs 32 0x65326391538132516190319032707260816021606520612085ba50b986a961a993b876a8b0a8b098709853b780976097b387a087908721b690a670868076a9b497b487b495b475b476a491a461a4a894ba74a174b2547254a073a063506260526391547174ba86a964a961a993b863b8b6a876a865a861a8a3b7b3a763973197b387a387508742b6a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b154b0835471425170418031))).map Grid.toRows)
private def box30343_14_gram8_run0 : Option (Grid 12) := box30343_14_gram8_run0Rows.map Grid.ofRows
private theorem box30343_14_gram8_run0_eq : (box30343_14_gram7_left.bind (run row30343Orientation.signs 32 0x65326391538132516190319032707260816021606520612085ba50b986a961a993b876a8b0a8b098709853b780976097b387a087908721b690a670868076a9b497b487b495b475b476a491a461a4a894ba74a174b2547254a073a063506260526391547174ba86a964a961a993b863b8b6a876a865a861a8a3b7b3a763973197b387a387508742b6a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b154b0835471425170418031)) = box30343_14_gram8_run0 := by decide +kernel

private def box30343_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram8_run0.bind (run row30343Orientation.signs 32 0x65326391538132516190319032707260816021606520612085ba50b986a961a993b876a8b0a8b098709853b780976097b387a087908721b690a670868076a9b497b487b495b475b476a491a461a4a894ba74a174b2547254a073a063506260526391547174ba86a964a961a993b8))).map Grid.toRows)
private def box30343_14_gram8_run32 : Option (Grid 12) := box30343_14_gram8_run32Rows.map Grid.ofRows
private theorem box30343_14_gram8_run32_eq : (box30343_14_gram8_run0.bind (run row30343Orientation.signs 32 0x65326391538132516190319032707260816021606520612085ba50b986a961a993b876a8b0a8b098709853b780976097b387a087908721b690a670868076a9b497b487b495b475b476a491a461a4a894ba74a174b2547254a073a063506260526391547174ba86a964a961a993b8)) = box30343_14_gram8_run32 := by decide +kernel

private def box30343_14_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram8_run32.bind (run row30343Orientation.signs 23 0x65326391538132516190319032707260816021606520612085ba50b986a961a993b876a8b0a8b098709853b78097))).map Grid.toRows)
private def box30343_14_gram8_run64 : Option (Grid 12) := box30343_14_gram8_run64Rows.map Grid.ofRows
private theorem box30343_14_gram8_run64_eq : (box30343_14_gram8_run32.bind (run row30343Orientation.signs 23 0x65326391538132516190319032707260816021606520612085ba50b986a961a993b876a8b0a8b098709853b78097)) = box30343_14_gram8_run64 := by decide +kernel

private theorem box30343_14_gram8_run : box30343_14_gram7_left.bind (run row30343Orientation.signs 87 0x65326391538132516190319032707260816021606520612085ba50b986a961a993b876a8b0a8b098709853b780976097b387a087908721b690a670868076a9b497b487b495b475b476a491a461a4a894ba74a174b2547254a073a063506260526391547174ba86a964a961a993b863b8b6a876a865a861a8a3b7b3a763973197b387a387508742b6a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b154b0835471425170418031) = box30343_14_gram8_run64 :=
  run_from_eq row30343Orientation.signs 32 55 0x65326391538132516190319032707260816021606520612085ba50b986a961a993b876a8b0a8b098709853b780976097b387a087908721b690a670868076a9b497b487b495b475b476a491a461a4a894ba74a174b2547254a073a063506260526391547174ba86a964a961a993b863b8b6a876a865a861a8a3b7b3a763973197b387a387508742b6a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b154b0835471425170418031 box30343_14_gram8_run0_eq (run_from_eq row30343Orientation.signs 32 23 0x65326391538132516190319032707260816021606520612085ba50b986a961a993b876a8b0a8b098709853b780976097b387a087908721b690a670868076a9b497b487b495b475b476a491a461a4a894ba74a174b2547254a073a063506260526391547174ba86a964a961a993b8 box30343_14_gram8_run32_eq (box30343_14_gram8_run64_eq))

def box30343_14_gram8 : Tree 12 := .close 87 0x65326391538132516190319032707260816021606520612085ba50b986a961a993b876a8b0a8b098709853b780976097b387a087908721b690a670868076a9b497b487b495b475b476a491a461a4a894ba74a174b2547254a073a063506260526391547174ba86a964a961a993b863b8b6a876a865a861a8a3b7b3a763973197b387a387508742b6a9b4a8b497b487b4a5b485b475b481b491a461a4ba74b174a174b154b0835471425170418031
private theorem box30343_14_gram8_checked : box30343_14_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box30343_14_gram8_run (by decide +kernel)

private def box30343_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram7_right.bind (run row30343Orientation.signs 32 0x60526091908161808160652050ba86a961a965a8b09780976097908790a68076a5b4a1b481b476a491a4a894b154b0837083a073807350626052a0b15471803186a964a976a865a831b7b387a3875087a9b497b487b4a5b485b475b481b461a4ba74b174a174b154b08370418031))).map Grid.toRows)
private def box30343_14_gram9_run0 : Option (Grid 12) := box30343_14_gram9_run0Rows.map Grid.ofRows
private theorem box30343_14_gram9_run0_eq : (box30343_14_gram7_right.bind (run row30343Orientation.signs 32 0x60526091908161808160652050ba86a961a965a8b09780976097908790a68076a5b4a1b481b476a491a4a894b154b0837083a073807350626052a0b15471803186a964a976a865a831b7b387a3875087a9b497b487b4a5b485b475b481b461a4ba74b174a174b154b08370418031)) = box30343_14_gram9_run0 := by decide +kernel

private def box30343_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram9_run0.bind (run row30343Orientation.signs 23 0x60526091908161808160652050ba86a961a965a8b09780976097908790a68076a5b4a1b481b476a491a4a894b154))).map Grid.toRows)
private def box30343_14_gram9_run32 : Option (Grid 12) := box30343_14_gram9_run32Rows.map Grid.ofRows
private theorem box30343_14_gram9_run32_eq : (box30343_14_gram9_run0.bind (run row30343Orientation.signs 23 0x60526091908161808160652050ba86a961a965a8b09780976097908790a68076a5b4a1b481b476a491a4a894b154)) = box30343_14_gram9_run32 := by decide +kernel

private theorem box30343_14_gram9_run : box30343_14_gram7_right.bind (run row30343Orientation.signs 55 0x60526091908161808160652050ba86a961a965a8b09780976097908790a68076a5b4a1b481b476a491a4a894b154b0837083a073807350626052a0b15471803186a964a976a865a831b7b387a3875087a9b497b487b4a5b485b475b481b461a4ba74b174a174b154b08370418031) = box30343_14_gram9_run32 :=
  run_from_eq row30343Orientation.signs 32 23 0x60526091908161808160652050ba86a961a965a8b09780976097908790a68076a5b4a1b481b476a491a4a894b154b0837083a073807350626052a0b15471803186a964a976a865a831b7b387a3875087a9b497b487b4a5b485b475b481b461a4ba74b174a174b154b08370418031 box30343_14_gram9_run0_eq (box30343_14_gram9_run32_eq)

def box30343_14_gram9 : Tree 12 := .close 55 0x60526091908161808160652050ba86a961a965a8b09780976097908790a68076a5b4a1b481b476a491a4a894b154b0837083a073807350626052a0b15471803186a964a976a865a831b7b387a3875087a9b497b487b4a5b485b475b481b461a4ba74b174a174b154b08370418031
private theorem box30343_14_gram9_checked : box30343_14_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram9_run (by decide +kernel)

def box30343_14_gram7 : Tree 12 := .split 45 0x75b4547175b4547175b4547175b4547175b45471403174ba64a943b8b6a864a83197b38742b5b29587b495b475b491a4a894b694a394ba74547174ba92a6a9b475b481a4ba74a174547174ba64a964a875b4a894ba7495715471 4 7 (-86311399983385) box30343_14_gram8 box30343_14_gram9
private theorem box30343_14_gram7_checked : box30343_14_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box30343_14_gram7_run box30343_14_gram7_left_eq box30343_14_gram7_right_eq box30343_14_gram8_checked box30343_14_gram9_checked

def box30343_14_gram3 : Tree 12 := .split 25 0x74baba74719374baa9b497b476a491a4ba74a17474ba64a964a8a894ba7474baa9b4ba74547174baa9b84397a8b475b4ba74 1 7 (-160513158733510) box30343_14_gram4 box30343_14_gram7
private theorem box30343_14_gram3_checked : box30343_14_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_14_gram3_run box30343_14_gram3_left_eq box30343_14_gram3_right_eq box30343_14_gram4_checked box30343_14_gram7_checked

private def box30343_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram2_right.bind (run row30343Orientation.signs 15 0x754154b1b15454b1b15454b1b15454b1b15454b1b15454b1b15454b1b174))).map Grid.toRows)
private def box30343_14_gram10_run0 : Option (Grid 12) := box30343_14_gram10_run0Rows.map Grid.ofRows
private theorem box30343_14_gram10_run0_eq : (box30343_14_gram2_right.bind (run row30343Orientation.signs 15 0x754154b1b15454b1b15454b1b15454b1b15454b1b15454b1b15454b1b174)) = box30343_14_gram10_run0 := by decide +kernel

private theorem box30343_14_gram10_run : box30343_14_gram2_right.bind (run row30343Orientation.signs 15 0x754154b1b15454b1b15454b1b15454b1b15454b1b15454b1b15454b1b174) = box30343_14_gram10_run0 :=
  box30343_14_gram10_run0_eq

private def box30343_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram10_run0 0 0 1 7 (-161960517847824) false).map Grid.toRows)
private def box30343_14_gram10_left : Option (Grid 12) := box30343_14_gram10_leftRows.map Grid.ofRows
private theorem box30343_14_gram10_left_eq : splitChild? row30343Orientation.signs box30343_14_gram10_run0 0 0 1 7 (-161960517847824) false = box30343_14_gram10_left := by decide +kernel

private def box30343_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram10_run0 0 0 1 7 (-161960517847824) true).map Grid.toRows)
private def box30343_14_gram10_right : Option (Grid 12) := box30343_14_gram10_rightRows.map Grid.ofRows
private theorem box30343_14_gram10_right_eq : splitChild? row30343Orientation.signs box30343_14_gram10_run0 0 0 1 7 (-161960517847824) true = box30343_14_gram10_right := by decide +kernel

private def box30343_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram10_left.bind (run row30343Orientation.signs 9 0x754154b775b454717451754175b454717541))).map Grid.toRows)
private def box30343_14_gram11_run0 : Option (Grid 12) := box30343_14_gram11_run0Rows.map Grid.ofRows
private theorem box30343_14_gram11_run0_eq : (box30343_14_gram10_left.bind (run row30343Orientation.signs 9 0x754154b775b454717451754175b454717541)) = box30343_14_gram11_run0 := by decide +kernel

private theorem box30343_14_gram11_run : box30343_14_gram10_left.bind (run row30343Orientation.signs 9 0x754154b775b454717451754175b454717541) = box30343_14_gram11_run0 :=
  box30343_14_gram11_run0_eq

def box30343_14_gram11 : Tree 12 := .close 9 0x754154b775b454717451754175b454717541
private theorem box30343_14_gram11_checked : box30343_14_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box30343_14_gram11_run (by decide +kernel)

private def box30343_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram10_right.bind (run row30343Orientation.signs 28 0x71b4b15454717451754175b471b4b15454717451754175b471b4b15454717451754175b471b4b15454717451754175b45471754175b45471))).map Grid.toRows)
private def box30343_14_gram12_run0 : Option (Grid 12) := box30343_14_gram12_run0Rows.map Grid.ofRows
private theorem box30343_14_gram12_run0_eq : (box30343_14_gram10_right.bind (run row30343Orientation.signs 28 0x71b4b15454717451754175b471b4b15454717451754175b471b4b15454717451754175b471b4b15454717451754175b45471754175b45471)) = box30343_14_gram12_run0 := by decide +kernel

private theorem box30343_14_gram12_run : box30343_14_gram10_right.bind (run row30343Orientation.signs 28 0x71b4b15454717451754175b471b4b15454717451754175b471b4b15454717451754175b471b4b15454717451754175b45471754175b45471) = box30343_14_gram12_run0 :=
  box30343_14_gram12_run0_eq

def box30343_14_gram12 : Tree 12 := .close 28 0x71b4b15454717451754175b471b4b15454717451754175b471b4b15454717451754175b471b4b15454717451754175b45471754175b45471
private theorem box30343_14_gram12_checked : box30343_14_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram12_run (by decide +kernel)

def box30343_14_gram10 : Tree 12 := .split 15 0x754154b1b15454b1b15454b1b15454b1b15454b1b15454b1b15454b1b174 1 7 (-161960517847824) box30343_14_gram11 box30343_14_gram12
private theorem box30343_14_gram10_checked : box30343_14_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box30343_14_gram10_run box30343_14_gram10_left_eq box30343_14_gram10_right_eq box30343_14_gram11_checked box30343_14_gram12_checked

def box30343_14_gram2 : Tree 12 := .split 0 0x0 4 7 (-73149055251517) box30343_14_gram3 box30343_14_gram10
theorem box30343_14_gram2_checked : box30343_14_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_14_gram2_run box30343_14_gram2_left_eq box30343_14_gram2_right_eq box30343_14_gram3_checked box30343_14_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

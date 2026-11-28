module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box04.Bounds

/-! # Gram checks for row 30343 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_4_gram1_run : box30343_4_gram0_left.bind (run row30343Orientation.signs 0 0x0) = box30343_4_gram0_left :=
  run_from_zero row30343Orientation.signs 0 box30343_4_gram0_left

private def box30343_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram0_left 0 0 1 7 (-134996764727915) false).map Grid.toRows)
private def box30343_4_gram1_left : Option (Grid 12) := box30343_4_gram1_leftRows.map Grid.ofRows
private theorem box30343_4_gram1_left_eq : splitChild? row30343Orientation.signs box30343_4_gram0_left 0 0 1 7 (-134996764727915) false = box30343_4_gram1_left := by decide +kernel

private def box30343_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram0_left 0 0 1 7 (-134996764727915) true).map Grid.toRows)
private def box30343_4_gram1_right : Option (Grid 12) := box30343_4_gram1_rightRows.map Grid.ofRows
private theorem box30343_4_gram1_right_eq : splitChild? row30343Orientation.signs box30343_4_gram0_left 0 0 1 7 (-134996764727915) true = box30343_4_gram1_right := by decide +kernel

private theorem box30343_4_gram2_run : box30343_4_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_4_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_4_gram1_left

private def box30343_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram1_left 0 0 4 7 (-70332766039555) false).map Grid.toRows)
private def box30343_4_gram2_left : Option (Grid 12) := box30343_4_gram2_leftRows.map Grid.ofRows
private theorem box30343_4_gram2_left_eq : splitChild? row30343Orientation.signs box30343_4_gram1_left 0 0 4 7 (-70332766039555) false = box30343_4_gram2_left := by decide +kernel

private def box30343_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram1_left 0 0 4 7 (-70332766039555) true).map Grid.toRows)
private def box30343_4_gram2_right : Option (Grid 12) := box30343_4_gram2_rightRows.map Grid.ofRows
private theorem box30343_4_gram2_right_eq : splitChild? row30343Orientation.signs box30343_4_gram1_left 0 0 4 7 (-70332766039555) true = box30343_4_gram2_right := by decide +kernel

private def box30343_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram2_left.bind (run row30343Orientation.signs 21 0x719354b174ba76a491a4ba74b174a17474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74))).map Grid.toRows)
private def box30343_4_gram3_run0 : Option (Grid 12) := box30343_4_gram3_run0Rows.map Grid.ofRows
private theorem box30343_4_gram3_run0_eq : (box30343_4_gram2_left.bind (run row30343Orientation.signs 21 0x719354b174ba76a491a4ba74b174a17474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74)) = box30343_4_gram3_run0 := by decide +kernel

private theorem box30343_4_gram3_run : box30343_4_gram2_left.bind (run row30343Orientation.signs 21 0x719354b174ba76a491a4ba74b174a17474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74) = box30343_4_gram3_run0 :=
  box30343_4_gram3_run0_eq

private def box30343_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram3_run0 0 0 1 7 (-165184661787847) false).map Grid.toRows)
private def box30343_4_gram3_left : Option (Grid 12) := box30343_4_gram3_leftRows.map Grid.ofRows
private theorem box30343_4_gram3_left_eq : splitChild? row30343Orientation.signs box30343_4_gram3_run0 0 0 1 7 (-165184661787847) false = box30343_4_gram3_left := by decide +kernel

private def box30343_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram3_run0 0 0 1 7 (-165184661787847) true).map Grid.toRows)
private def box30343_4_gram3_right : Option (Grid 12) := box30343_4_gram3_rightRows.map Grid.ofRows
private theorem box30343_4_gram3_right_eq : splitChild? row30343Orientation.signs box30343_4_gram3_run0 0 0 1 7 (-165184661787847) true = box30343_4_gram3_right := by decide +kernel

private def box30343_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram3_left.bind (run row30343Orientation.signs 32 0x7541543174ba43b854b753b7b3a731a7a385a5b485b475b4a1b471b4ba74b154b3915471745175415341543153b7319775b471b491a4b154547175415341543143b8a5b753b7a1b73197b38797b487b475b4a1b491a4a174b15454717541))).map Grid.toRows)
private def box30343_4_gram4_run0 : Option (Grid 12) := box30343_4_gram4_run0Rows.map Grid.ofRows
private theorem box30343_4_gram4_run0_eq : (box30343_4_gram3_left.bind (run row30343Orientation.signs 32 0x7541543174ba43b854b753b7b3a731a7a385a5b485b475b4a1b471b4ba74b154b3915471745175415341543153b7319775b471b491a4b154547175415341543143b8a5b753b7a1b73197b38797b487b475b4a1b491a4a174b15454717541)) = box30343_4_gram4_run0 := by decide +kernel

private def box30343_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram4_run0.bind (run row30343Orientation.signs 15 0x7541543174ba43b854b753b7b3a731a7a385a5b485b475b4a1b471b4ba74))).map Grid.toRows)
private def box30343_4_gram4_run32 : Option (Grid 12) := box30343_4_gram4_run32Rows.map Grid.ofRows
private theorem box30343_4_gram4_run32_eq : (box30343_4_gram4_run0.bind (run row30343Orientation.signs 15 0x7541543174ba43b854b753b7b3a731a7a385a5b485b475b4a1b471b4ba74)) = box30343_4_gram4_run32 := by decide +kernel

private theorem box30343_4_gram4_run : box30343_4_gram3_left.bind (run row30343Orientation.signs 47 0x7541543174ba43b854b753b7b3a731a7a385a5b485b475b4a1b471b4ba74b154b3915471745175415341543153b7319775b471b491a4b154547175415341543143b8a5b753b7a1b73197b38797b487b475b4a1b491a4a174b15454717541) = box30343_4_gram4_run32 :=
  run_from_eq row30343Orientation.signs 32 15 0x7541543174ba43b854b753b7b3a731a7a385a5b485b475b4a1b471b4ba74b154b3915471745175415341543153b7319775b471b491a4b154547175415341543143b8a5b753b7a1b73197b38797b487b475b4a1b491a4a174b15454717541 box30343_4_gram4_run0_eq (box30343_4_gram4_run32_eq)

def box30343_4_gram4 : Tree 12 := .close 47 0x7541543174ba43b854b753b7b3a731a7a385a5b485b475b4a1b471b4ba74b154b3915471745175415341543153b7319775b471b491a4b154547175415341543143b8a5b753b7a1b73197b38797b487b475b4a1b491a4a174b15454717541
private theorem box30343_4_gram4_checked : box30343_4_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box30343_4_gram4_run (by decide +kernel)

private def box30343_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram3_right.bind (run row30343Orientation.signs 32 0x6582821021ba65a8a2868076a5b485b4b2547083605254714251821082b965a8508742b6807621b5a5b485b475b4a1b481b4b254b15450626052547181b965a8508742b64296b295a5b495b485b475b491a4a894b1545471425164a9b6a876a892a6a296a9b487b475b49584ba74b174a174547175417041))).map Grid.toRows)
private def box30343_4_gram5_run0 : Option (Grid 12) := box30343_4_gram5_run0Rows.map Grid.ofRows
private theorem box30343_4_gram5_run0_eq : (box30343_4_gram3_right.bind (run row30343Orientation.signs 32 0x6582821021ba65a8a2868076a5b485b4b2547083605254714251821082b965a8508742b6807621b5a5b485b475b4a1b481b4b254b15450626052547181b965a8508742b64296b295a5b495b485b475b491a4a894b1545471425164a9b6a876a892a6a296a9b487b475b49584ba74b174a174547175417041)) = box30343_4_gram5_run0 := by decide +kernel

private def box30343_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram5_run0.bind (run row30343Orientation.signs 28 0x6582821021ba65a8a2868076a5b485b4b2547083605254714251821082b965a8508742b6807621b5a5b485b475b4a1b481b4b254b1545062))).map Grid.toRows)
private def box30343_4_gram5_run32 : Option (Grid 12) := box30343_4_gram5_run32Rows.map Grid.ofRows
private theorem box30343_4_gram5_run32_eq : (box30343_4_gram5_run0.bind (run row30343Orientation.signs 28 0x6582821021ba65a8a2868076a5b485b4b2547083605254714251821082b965a8508742b6807621b5a5b485b475b4a1b481b4b254b1545062)) = box30343_4_gram5_run32 := by decide +kernel

private theorem box30343_4_gram5_run : box30343_4_gram3_right.bind (run row30343Orientation.signs 60 0x6582821021ba65a8a2868076a5b485b4b2547083605254714251821082b965a8508742b6807621b5a5b485b475b4a1b481b4b254b15450626052547181b965a8508742b64296b295a5b495b485b475b491a4a894b1545471425164a9b6a876a892a6a296a9b487b475b49584ba74b174a174547175417041) = box30343_4_gram5_run32 :=
  run_from_eq row30343Orientation.signs 32 28 0x6582821021ba65a8a2868076a5b485b4b2547083605254714251821082b965a8508742b6807621b5a5b485b475b4a1b481b4b254b15450626052547181b965a8508742b64296b295a5b495b485b475b491a4a894b1545471425164a9b6a876a892a6a296a9b487b475b49584ba74b174a174547175417041 box30343_4_gram5_run0_eq (box30343_4_gram5_run32_eq)

def box30343_4_gram5 : Tree 12 := .close 60 0x6582821021ba65a8a2868076a5b485b4b2547083605254714251821082b965a8508742b6807621b5a5b485b475b4a1b481b4b254b15450626052547181b965a8508742b64296b295a5b495b485b475b491a4a894b1545471425164a9b6a876a892a6a296a9b487b475b49584ba74b174a174547175417041
private theorem box30343_4_gram5_checked : box30343_4_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box30343_4_gram5_run (by decide +kernel)

def box30343_4_gram3 : Tree 12 := .split 21 0x719354b174ba76a491a4ba74b174a17474ba64a964a8a8948794ba7474baa9b497b4ba7474baa9b8ba74 1 7 (-165184661787847) box30343_4_gram4 box30343_4_gram5
private theorem box30343_4_gram3_checked : box30343_4_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_4_gram3_run box30343_4_gram3_left_eq box30343_4_gram3_right_eq box30343_4_gram4_checked box30343_4_gram5_checked

private def box30343_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram2_right.bind (run row30343Orientation.signs 15 0x534143b854b753b7b3973197b38797b487b47451754154b775b487947541))).map Grid.toRows)
private def box30343_4_gram6_run0 : Option (Grid 12) := box30343_4_gram6_run0Rows.map Grid.ofRows
private theorem box30343_4_gram6_run0_eq : (box30343_4_gram2_right.bind (run row30343Orientation.signs 15 0x534143b854b753b7b3973197b38797b487b47451754154b775b487947541)) = box30343_4_gram6_run0 := by decide +kernel

private theorem box30343_4_gram6_run : box30343_4_gram2_right.bind (run row30343Orientation.signs 15 0x534143b854b753b7b3973197b38797b487b47451754154b775b487947541) = box30343_4_gram6_run0 :=
  box30343_4_gram6_run0_eq

def box30343_4_gram6 : Tree 12 := .close 15 0x534143b854b753b7b3973197b38797b487b47451754154b775b487947541
private theorem box30343_4_gram6_checked : box30343_4_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box30343_4_gram6_run (by decide +kernel)

def box30343_4_gram2 : Tree 12 := .split 0 0x0 4 7 (-70332766039555) box30343_4_gram3 box30343_4_gram6
private theorem box30343_4_gram2_checked : box30343_4_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_4_gram2_run box30343_4_gram2_left_eq box30343_4_gram2_right_eq box30343_4_gram3_checked box30343_4_gram6_checked

private theorem box30343_4_gram7_run : box30343_4_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_4_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_4_gram1_right

private def box30343_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram1_right 0 0 4 7 (-70332766039555) false).map Grid.toRows)
private def box30343_4_gram7_left : Option (Grid 12) := box30343_4_gram7_leftRows.map Grid.ofRows
private theorem box30343_4_gram7_left_eq : splitChild? row30343Orientation.signs box30343_4_gram1_right 0 0 4 7 (-70332766039555) false = box30343_4_gram7_left := by decide +kernel

private def box30343_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram1_right 0 0 4 7 (-70332766039555) true).map Grid.toRows)
private def box30343_4_gram7_right : Option (Grid 12) := box30343_4_gram7_rightRows.map Grid.ofRows
private theorem box30343_4_gram7_right_eq : splitChild? row30343Orientation.signs box30343_4_gram1_right 0 0 4 7 (-70332766039555) true = box30343_4_gram7_right := by decide +kernel

private def box30343_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram7_left.bind (run row30343Orientation.signs 21 0x74ba64a9a9b476a481a4ba74a17474ba64a964a8a8948794ba7474ba92a6a9b497b4ba7474baa9b8ba74))).map Grid.toRows)
private def box30343_4_gram8_run0 : Option (Grid 12) := box30343_4_gram8_run0Rows.map Grid.ofRows
private theorem box30343_4_gram8_run0_eq : (box30343_4_gram7_left.bind (run row30343Orientation.signs 21 0x74ba64a9a9b476a481a4ba74a17474ba64a964a8a8948794ba7474ba92a6a9b497b4ba7474baa9b8ba74)) = box30343_4_gram8_run0 := by decide +kernel

private theorem box30343_4_gram8_run : box30343_4_gram7_left.bind (run row30343Orientation.signs 21 0x74ba64a9a9b476a481a4ba74a17474ba64a964a8a8948794ba7474ba92a6a9b497b4ba7474baa9b8ba74) = box30343_4_gram8_run0 :=
  box30343_4_gram8_run0_eq

private def box30343_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram8_run0 0 0 1 7 (-104126534884631) false).map Grid.toRows)
private def box30343_4_gram8_left : Option (Grid 12) := box30343_4_gram8_leftRows.map Grid.ofRows
private theorem box30343_4_gram8_left_eq : splitChild? row30343Orientation.signs box30343_4_gram8_run0 0 0 1 7 (-104126534884631) false = box30343_4_gram8_left := by decide +kernel

private def box30343_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram8_run0 0 0 1 7 (-104126534884631) true).map Grid.toRows)
private def box30343_4_gram8_right : Option (Grid 12) := box30343_4_gram8_rightRows.map Grid.ofRows
private theorem box30343_4_gram8_right_eq : splitChild? row30343Orientation.signs box30343_4_gram8_run0 0 0 1 7 (-104126534884631) true = box30343_4_gram8_right := by decide +kernel

private def box30343_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram8_left.bind (run row30343Orientation.signs 32 0x321021ba3197a29692b49184b2543254b1545342547142512130321021ba5397319742b695b475b481b49184b2543254b15454714251539742b6b29595b475b481b4b1549571547164a943b8b6a853b7b38792a642a6a296a9b497b487b475b4a894b694ba74b1745471))).map Grid.toRows)
private def box30343_4_gram9_run0 : Option (Grid 12) := box30343_4_gram9_run0Rows.map Grid.ofRows
private theorem box30343_4_gram9_run0_eq : (box30343_4_gram8_left.bind (run row30343Orientation.signs 32 0x321021ba3197a29692b49184b2543254b1545342547142512130321021ba5397319742b695b475b481b49184b2543254b15454714251539742b6b29595b475b481b4b1549571547164a943b8b6a853b7b38792a642a6a296a9b497b487b475b4a894b694ba74b1745471)) = box30343_4_gram9_run0 := by decide +kernel

private def box30343_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram9_run0.bind (run row30343Orientation.signs 21 0x321021ba3197a29692b49184b2543254b1545342547142512130321021ba5397319742b695b475b481b4))).map Grid.toRows)
private def box30343_4_gram9_run32 : Option (Grid 12) := box30343_4_gram9_run32Rows.map Grid.ofRows
private theorem box30343_4_gram9_run32_eq : (box30343_4_gram9_run0.bind (run row30343Orientation.signs 21 0x321021ba3197a29692b49184b2543254b1545342547142512130321021ba5397319742b695b475b481b4)) = box30343_4_gram9_run32 := by decide +kernel

private theorem box30343_4_gram9_run : box30343_4_gram8_left.bind (run row30343Orientation.signs 53 0x321021ba3197a29692b49184b2543254b1545342547142512130321021ba5397319742b695b475b481b49184b2543254b15454714251539742b6b29595b475b481b4b1549571547164a943b8b6a853b7b38792a642a6a296a9b497b487b475b4a894b694ba74b1745471) = box30343_4_gram9_run32 :=
  run_from_eq row30343Orientation.signs 32 21 0x321021ba3197a29692b49184b2543254b1545342547142512130321021ba5397319742b695b475b481b49184b2543254b15454714251539742b6b29595b475b481b4b1549571547164a943b8b6a853b7b38792a642a6a296a9b497b487b475b4a894b694ba74b1745471 box30343_4_gram9_run0_eq (box30343_4_gram9_run32_eq)

def box30343_4_gram9 : Tree 12 := .close 53 0x321021ba3197a29692b49184b2543254b1545342547142512130321021ba5397319742b695b475b481b49184b2543254b15454714251539742b6b29595b475b481b4b1549571547164a943b8b6a853b7b38792a642a6a296a9b497b487b475b4a894b694ba74b1745471
private theorem box30343_4_gram9_checked : box30343_4_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box30343_4_gram9_run (by decide +kernel)

private def box30343_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram8_right.bind (run row30343Orientation.signs 10 0xa394918454b143b8b38787b481b4b1a481a4a174))).map Grid.toRows)
private def box30343_4_gram10_run0 : Option (Grid 12) := box30343_4_gram10_run0Rows.map Grid.ofRows
private theorem box30343_4_gram10_run0_eq : (box30343_4_gram8_right.bind (run row30343Orientation.signs 10 0xa394918454b143b8b38787b481b4b1a481a4a174)) = box30343_4_gram10_run0 := by decide +kernel

private theorem box30343_4_gram10_run : box30343_4_gram8_right.bind (run row30343Orientation.signs 10 0xa394918454b143b8b38787b481b4b1a481a4a174) = box30343_4_gram10_run0 :=
  box30343_4_gram10_run0_eq

private def box30343_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram10_run0 0 0 4 7 (-87916507735573) false).map Grid.toRows)
private def box30343_4_gram10_left : Option (Grid 12) := box30343_4_gram10_leftRows.map Grid.ofRows
private theorem box30343_4_gram10_left_eq : splitChild? row30343Orientation.signs box30343_4_gram10_run0 0 0 4 7 (-87916507735573) false = box30343_4_gram10_left := by decide +kernel

private def box30343_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram10_run0 0 0 4 7 (-87916507735573) true).map Grid.toRows)
private def box30343_4_gram10_right : Option (Grid 12) := box30343_4_gram10_rightRows.map Grid.ofRows
private theorem box30343_4_gram10_right_eq : splitChild? row30343Orientation.signs box30343_4_gram10_run0 0 0 4 7 (-87916507735573) true = box30343_4_gram10_right := by decide +kernel

private def box30343_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram10_left.bind (run row30343Orientation.signs 32 0x907697b460b476a470647093b0439043906260527091b04190415041403174ba64b993b843b8b6a876a865a831a73197b387a38792a6a8b497b487b4a5b4ba74a174))).map Grid.toRows)
private def box30343_4_gram11_run0 : Option (Grid 12) := box30343_4_gram11_run0Rows.map Grid.ofRows
private theorem box30343_4_gram11_run0_eq : (box30343_4_gram10_left.bind (run row30343Orientation.signs 32 0x907697b460b476a470647093b0439043906260527091b04190415041403174ba64b993b843b8b6a876a865a831a73197b387a38792a6a8b497b487b4a5b4ba74a174)) = box30343_4_gram11_run0 := by decide +kernel

private def box30343_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram11_run0.bind (run row30343Orientation.signs 1 0x9076))).map Grid.toRows)
private def box30343_4_gram11_run32 : Option (Grid 12) := box30343_4_gram11_run32Rows.map Grid.ofRows
private theorem box30343_4_gram11_run32_eq : (box30343_4_gram11_run0.bind (run row30343Orientation.signs 1 0x9076)) = box30343_4_gram11_run32 := by decide +kernel

private theorem box30343_4_gram11_run : box30343_4_gram10_left.bind (run row30343Orientation.signs 33 0x907697b460b476a470647093b0439043906260527091b04190415041403174ba64b993b843b8b6a876a865a831a73197b387a38792a6a8b497b487b4a5b4ba74a174) = box30343_4_gram11_run32 :=
  run_from_eq row30343Orientation.signs 32 1 0x907697b460b476a470647093b0439043906260527091b04190415041403174ba64b993b843b8b6a876a865a831a73197b387a38792a6a8b497b487b4a5b4ba74a174 box30343_4_gram11_run0_eq (box30343_4_gram11_run32_eq)

def box30343_4_gram11 : Tree 12 := .close 33 0x907697b460b476a470647093b0439043906260527091b04190415041403174ba64b993b843b8b6a876a865a831a73197b387a38792a6a8b497b487b4a5b4ba74a174
private theorem box30343_4_gram11_checked : box30343_4_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box30343_4_gram11_run (by decide +kernel)

private def box30343_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram10_right.bind (run row30343Orientation.signs 25 0x706470939062605290415041403164a993b843b876a865a83197b387938792a6a296a9b4a8b497b487b4a5b4ba7491745471))).map Grid.toRows)
private def box30343_4_gram12_run0 : Option (Grid 12) := box30343_4_gram12_run0Rows.map Grid.ofRows
private theorem box30343_4_gram12_run0_eq : (box30343_4_gram10_right.bind (run row30343Orientation.signs 25 0x706470939062605290415041403164a993b843b876a865a83197b387938792a6a296a9b4a8b497b487b4a5b4ba7491745471)) = box30343_4_gram12_run0 := by decide +kernel

private theorem box30343_4_gram12_run : box30343_4_gram10_right.bind (run row30343Orientation.signs 25 0x706470939062605290415041403164a993b843b876a865a83197b387938792a6a296a9b4a8b497b487b4a5b4ba7491745471) = box30343_4_gram12_run0 :=
  box30343_4_gram12_run0_eq

def box30343_4_gram12 : Tree 12 := .close 25 0x706470939062605290415041403164a993b843b876a865a83197b387938792a6a296a9b4a8b497b487b4a5b4ba7491745471
private theorem box30343_4_gram12_checked : box30343_4_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box30343_4_gram12_run (by decide +kernel)

def box30343_4_gram10 : Tree 12 := .split 10 0xa394918454b143b8b38787b481b4b1a481a4a174 4 7 (-87916507735573) box30343_4_gram11 box30343_4_gram12
private theorem box30343_4_gram10_checked : box30343_4_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box30343_4_gram10_run box30343_4_gram10_left_eq box30343_4_gram10_right_eq box30343_4_gram11_checked box30343_4_gram12_checked

def box30343_4_gram8 : Tree 12 := .split 21 0x74ba64a9a9b476a481a4ba74a17474ba64a964a8a8948794ba7474ba92a6a9b497b4ba7474baa9b8ba74 1 7 (-104126534884631) box30343_4_gram9 box30343_4_gram10
private theorem box30343_4_gram8_checked : box30343_4_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box30343_4_gram8_run box30343_4_gram8_left_eq box30343_4_gram8_right_eq box30343_4_gram9_checked box30343_4_gram10_checked

private def box30343_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram7_right.bind (run row30343Orientation.signs 21 0x75b4547175b4547175b49584547175b4547175b4547153b775b480735471b397b38787b475b48794ba74))).map Grid.toRows)
private def box30343_4_gram13_run0 : Option (Grid 12) := box30343_4_gram13_run0Rows.map Grid.ofRows
private theorem box30343_4_gram13_run0_eq : (box30343_4_gram7_right.bind (run row30343Orientation.signs 21 0x75b4547175b4547175b49584547175b4547175b4547153b775b480735471b397b38787b475b48794ba74)) = box30343_4_gram13_run0 := by decide +kernel

private theorem box30343_4_gram13_run : box30343_4_gram7_right.bind (run row30343Orientation.signs 21 0x75b4547175b4547175b49584547175b4547175b4547153b775b480735471b397b38787b475b48794ba74) = box30343_4_gram13_run0 :=
  box30343_4_gram13_run0_eq

private def box30343_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram13_run0 0 0 1 7 (-104126534884631) false).map Grid.toRows)
private def box30343_4_gram13_left : Option (Grid 12) := box30343_4_gram13_leftRows.map Grid.ofRows
private theorem box30343_4_gram13_left_eq : splitChild? row30343Orientation.signs box30343_4_gram13_run0 0 0 1 7 (-104126534884631) false = box30343_4_gram13_left := by decide +kernel

private def box30343_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_4_gram13_run0 0 0 1 7 (-104126534884631) true).map Grid.toRows)
private def box30343_4_gram13_right : Option (Grid 12) := box30343_4_gram13_rightRows.map Grid.ofRows
private theorem box30343_4_gram13_right_eq : splitChild? row30343Orientation.signs box30343_4_gram13_run0 0 0 1 7 (-104126534884631) true = box30343_4_gram13_right := by decide +kernel

private def box30343_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram13_left.bind (run row30343Orientation.signs 32 0x805480734053506243814081547140717451705150414031531043b865a8b39753973197b3875087a8b497b487b4a5b495b485b475b491b481b471b4ba74b174b154547174517541704181b975b491b471b4b174b15454717541))).map Grid.toRows)
private def box30343_4_gram14_run0 : Option (Grid 12) := box30343_4_gram14_run0Rows.map Grid.ofRows
private theorem box30343_4_gram14_run0_eq : (box30343_4_gram13_left.bind (run row30343Orientation.signs 32 0x805480734053506243814081547140717451705150414031531043b865a8b39753973197b3875087a8b497b487b4a5b495b485b475b491b481b471b4ba74b174b154547174517541704181b975b491b471b4b174b15454717541)) = box30343_4_gram14_run0 := by decide +kernel

private def box30343_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram14_run0.bind (run row30343Orientation.signs 13 0x8054807340535062438140815471407174517051504140315310))).map Grid.toRows)
private def box30343_4_gram14_run32 : Option (Grid 12) := box30343_4_gram14_run32Rows.map Grid.ofRows
private theorem box30343_4_gram14_run32_eq : (box30343_4_gram14_run0.bind (run row30343Orientation.signs 13 0x8054807340535062438140815471407174517051504140315310)) = box30343_4_gram14_run32 := by decide +kernel

private theorem box30343_4_gram14_run : box30343_4_gram13_left.bind (run row30343Orientation.signs 45 0x805480734053506243814081547140717451705150414031531043b865a8b39753973197b3875087a8b497b487b4a5b495b485b475b491b481b471b4ba74b174b154547174517541704181b975b491b471b4b174b15454717541) = box30343_4_gram14_run32 :=
  run_from_eq row30343Orientation.signs 32 13 0x805480734053506243814081547140717451705150414031531043b865a8b39753973197b3875087a8b497b487b4a5b495b485b475b491b481b471b4ba74b174b154547174517541704181b975b491b471b4b174b15454717541 box30343_4_gram14_run0_eq (box30343_4_gram14_run32_eq)

def box30343_4_gram14 : Tree 12 := .close 45 0x805480734053506243814081547140717451705150414031531043b865a8b39753973197b3875087a8b497b487b4a5b495b485b475b491b481b471b4ba74b174b154547174517541704181b975b491b471b4b174b15454717541
private theorem box30343_4_gram14_checked : box30343_4_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box30343_4_gram14_run (by decide +kernel)

private def box30343_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram13_right.bind (run row30343Orientation.signs 32 0x70a6a0867685608587b4a0b4b084508480547093758340838573b073a07380738753745350439062605240717051531093b843b8b374b354a35450439041403143b865a853974385a5b495b485b475b4531053973197704150419184408181b4b154547181b975b491b4b174b1545471))).map Grid.toRows)
private def box30343_4_gram15_run0 : Option (Grid 12) := box30343_4_gram15_run0Rows.map Grid.ofRows
private theorem box30343_4_gram15_run0_eq : (box30343_4_gram13_right.bind (run row30343Orientation.signs 32 0x70a6a0867685608587b4a0b4b084508480547093758340838573b073a07380738753745350439062605240717051531093b843b8b374b354a35450439041403143b865a853974385a5b495b485b475b4531053973197704150419184408181b4b154547181b975b491b4b174b1545471)) = box30343_4_gram15_run0 := by decide +kernel

private def box30343_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_4_gram15_run0.bind (run row30343Orientation.signs 24 0x70a6a0867685608587b4a0b4b084508480547093758340838573b073a073807387537453504390626052407170515310))).map Grid.toRows)
private def box30343_4_gram15_run32 : Option (Grid 12) := box30343_4_gram15_run32Rows.map Grid.ofRows
private theorem box30343_4_gram15_run32_eq : (box30343_4_gram15_run0.bind (run row30343Orientation.signs 24 0x70a6a0867685608587b4a0b4b084508480547093758340838573b073a073807387537453504390626052407170515310)) = box30343_4_gram15_run32 := by decide +kernel

private theorem box30343_4_gram15_run : box30343_4_gram13_right.bind (run row30343Orientation.signs 56 0x70a6a0867685608587b4a0b4b084508480547093758340838573b073a07380738753745350439062605240717051531093b843b8b374b354a35450439041403143b865a853974385a5b495b485b475b4531053973197704150419184408181b4b154547181b975b491b4b174b1545471) = box30343_4_gram15_run32 :=
  run_from_eq row30343Orientation.signs 32 24 0x70a6a0867685608587b4a0b4b084508480547093758340838573b073a07380738753745350439062605240717051531093b843b8b374b354a35450439041403143b865a853974385a5b495b485b475b4531053973197704150419184408181b4b154547181b975b491b4b174b1545471 box30343_4_gram15_run0_eq (box30343_4_gram15_run32_eq)

def box30343_4_gram15 : Tree 12 := .close 56 0x70a6a0867685608587b4a0b4b084508480547093758340838573b073a07380738753745350439062605240717051531093b843b8b374b354a35450439041403143b865a853974385a5b495b485b475b4531053973197704150419184408181b4b154547181b975b491b4b174b1545471
private theorem box30343_4_gram15_checked : box30343_4_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box30343_4_gram15_run (by decide +kernel)

def box30343_4_gram13 : Tree 12 := .split 21 0x75b4547175b4547175b49584547175b4547175b4547153b775b480735471b397b38787b475b48794ba74 1 7 (-104126534884631) box30343_4_gram14 box30343_4_gram15
private theorem box30343_4_gram13_checked : box30343_4_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box30343_4_gram13_run box30343_4_gram13_left_eq box30343_4_gram13_right_eq box30343_4_gram14_checked box30343_4_gram15_checked

def box30343_4_gram7 : Tree 12 := .split 0 0x0 4 7 (-70332766039555) box30343_4_gram8 box30343_4_gram13
private theorem box30343_4_gram7_checked : box30343_4_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_4_gram7_run box30343_4_gram7_left_eq box30343_4_gram7_right_eq box30343_4_gram8_checked box30343_4_gram13_checked

def box30343_4_gram1 : Tree 12 := .split 0 0x0 1 7 (-134996764727915) box30343_4_gram2 box30343_4_gram7
theorem box30343_4_gram1_checked : box30343_4_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_4_gram1_run box30343_4_gram1_left_eq box30343_4_gram1_right_eq box30343_4_gram2_checked box30343_4_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

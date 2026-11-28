module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8291_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box8291_10_start : Option (Grid 12) := box8291_10_startRows.map Grid.ofRows
private theorem box8291_10_start_eq : (some (angleStart row8291Pattern row8291Cuts (207482242207841, 207851678114774))) = box8291_10_start := by decide +kernel

private def box8291_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_start.bind (run row8291Orientation.signs 18 0x4371b96470314021321087a9b4a892a682a6a28651a4b374a864b25471438341a0412140))).map Grid.toRows)
private def box8291_10_gram0_run0 : Option (Grid 12) := box8291_10_gram0_run0Rows.map Grid.ofRows
private theorem box8291_10_gram0_run0_eq : (box8291_10_start.bind (run row8291Orientation.signs 18 0x4371b96470314021321087a9b4a892a682a6a28651a4b374a864b25471438341a0412140)) = box8291_10_gram0_run0 := by decide +kernel

private theorem box8291_10_gram0_run : box8291_10_start.bind (run row8291Orientation.signs 18 0x4371b96470314021321087a9b4a892a682a6a28651a4b374a864b25471438341a0412140) = box8291_10_gram0_run0 :=
  box8291_10_gram0_run0_eq

private def box8291_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram0_run0 0 0 0 6 (114965182942012) false).map Grid.toRows)
private def box8291_10_gram0_left : Option (Grid 12) := box8291_10_gram0_leftRows.map Grid.ofRows
private theorem box8291_10_gram0_left_eq : splitChild? row8291Orientation.signs box8291_10_gram0_run0 0 0 0 6 (114965182942012) false = box8291_10_gram0_left := by decide +kernel

private def box8291_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram0_run0 0 0 0 6 (114965182942012) true).map Grid.toRows)
private def box8291_10_gram0_right : Option (Grid 12) := box8291_10_gram0_rightRows.map Grid.ofRows
private theorem box8291_10_gram0_right_eq : splitChild? row8291Orientation.signs box8291_10_gram0_run0 0 0 0 6 (114965182942012) true = box8291_10_gram0_right := by decide +kernel

private theorem box8291_10_gram1_run : box8291_10_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_10_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_10_gram0_left

private def box8291_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram0_left 0 0 0 4 (80900398693581) false).map Grid.toRows)
private def box8291_10_gram1_left : Option (Grid 12) := box8291_10_gram1_leftRows.map Grid.ofRows
private theorem box8291_10_gram1_left_eq : splitChild? row8291Orientation.signs box8291_10_gram0_left 0 0 0 4 (80900398693581) false = box8291_10_gram1_left := by decide +kernel

private def box8291_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram0_left 0 0 0 4 (80900398693581) true).map Grid.toRows)
private def box8291_10_gram1_right : Option (Grid 12) := box8291_10_gram1_rightRows.map Grid.ofRows
private theorem box8291_10_gram1_right_eq : splitChild? row8291Orientation.signs box8291_10_gram0_left 0 0 0 4 (80900398693581) true = box8291_10_gram1_right := by decide +kernel

private def box8291_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240))).map Grid.toRows)
private def box8291_10_gram2_run0 : Option (Grid 12) := box8291_10_gram2_run0Rows.map Grid.ofRows
private theorem box8291_10_gram2_run0_eq : (box8291_10_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240)) = box8291_10_gram2_run0 := by decide +kernel

private theorem box8291_10_gram2_run : box8291_10_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240) = box8291_10_gram2_run0 :=
  box8291_10_gram2_run0_eq

private def box8291_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram2_run0 0 0 0 6 (69685450903131) false).map Grid.toRows)
private def box8291_10_gram2_left : Option (Grid 12) := box8291_10_gram2_leftRows.map Grid.ofRows
private theorem box8291_10_gram2_left_eq : splitChild? row8291Orientation.signs box8291_10_gram2_run0 0 0 0 6 (69685450903131) false = box8291_10_gram2_left := by decide +kernel

private def box8291_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram2_run0 0 0 0 6 (69685450903131) true).map Grid.toRows)
private def box8291_10_gram2_right : Option (Grid 12) := box8291_10_gram2_rightRows.map Grid.ofRows
private theorem box8291_10_gram2_right_eq : splitChild? row8291Orientation.signs box8291_10_gram2_run0 0 0 0 6 (69685450903131) true = box8291_10_gram2_right := by decide +kernel

private def box8291_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram2_left.bind (run row8291Orientation.signs 11 0x316063406310431060a880a640a6a096a08690646320))).map Grid.toRows)
private def box8291_10_gram3_run0 : Option (Grid 12) := box8291_10_gram3_run0Rows.map Grid.ofRows
private theorem box8291_10_gram3_run0_eq : (box8291_10_gram2_left.bind (run row8291Orientation.signs 11 0x316063406310431060a880a640a6a096a08690646320)) = box8291_10_gram3_run0 := by decide +kernel

private theorem box8291_10_gram3_run : box8291_10_gram2_left.bind (run row8291Orientation.signs 11 0x316063406310431060a880a640a6a096a08690646320) = box8291_10_gram3_run0 :=
  box8291_10_gram3_run0_eq

def box8291_10_gram3 : Tree 12 := .close 11 0x316063406310431060a880a640a6a096a08690646320
private theorem box8291_10_gram3_checked : box8291_10_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_10_gram3_run (by decide +kernel)

private def box8291_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram2_right.bind (run row8291Orientation.signs 3 0x908480a68062))).map Grid.toRows)
private def box8291_10_gram4_run0 : Option (Grid 12) := box8291_10_gram4_run0Rows.map Grid.ofRows
private theorem box8291_10_gram4_run0_eq : (box8291_10_gram2_right.bind (run row8291Orientation.signs 3 0x908480a68062)) = box8291_10_gram4_run0 := by decide +kernel

private theorem box8291_10_gram4_run : box8291_10_gram2_right.bind (run row8291Orientation.signs 3 0x908480a68062) = box8291_10_gram4_run0 :=
  box8291_10_gram4_run0_eq

private def box8291_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram4_run0 0 0 0 4 (52653058778915) false).map Grid.toRows)
private def box8291_10_gram4_left : Option (Grid 12) := box8291_10_gram4_leftRows.map Grid.ofRows
private theorem box8291_10_gram4_left_eq : splitChild? row8291Orientation.signs box8291_10_gram4_run0 0 0 0 4 (52653058778915) false = box8291_10_gram4_left := by decide +kernel

private def box8291_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram4_run0 0 0 0 4 (52653058778915) true).map Grid.toRows)
private def box8291_10_gram4_right : Option (Grid 12) := box8291_10_gram4_rightRows.map Grid.ofRows
private theorem box8291_10_gram4_right_eq : splitChild? row8291Orientation.signs box8291_10_gram4_run0 0 0 0 4 (52653058778915) true = box8291_10_gram4_right := by decide +kernel

private def box8291_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram4_left.bind (run row8291Orientation.signs 27 0x764074b87083831087a976a981a683a0a740a140769883a680a67096a064a3617031a320632090a4a084906480647143804132404310))).map Grid.toRows)
private def box8291_10_gram5_run0 : Option (Grid 12) := box8291_10_gram5_run0Rows.map Grid.ofRows
private theorem box8291_10_gram5_run0_eq : (box8291_10_gram4_left.bind (run row8291Orientation.signs 27 0x764074b87083831087a976a981a683a0a740a140769883a680a67096a064a3617031a320632090a4a084906480647143804132404310)) = box8291_10_gram5_run0 := by decide +kernel

private theorem box8291_10_gram5_run : box8291_10_gram4_left.bind (run row8291Orientation.signs 27 0x764074b87083831087a976a981a683a0a740a140769883a680a67096a064a3617031a320632090a4a084906480647143804132404310) = box8291_10_gram5_run0 :=
  box8291_10_gram5_run0_eq

def box8291_10_gram5 : Tree 12 := .close 27 0x764074b87083831087a976a981a683a0a740a140769883a680a67096a064a3617031a320632090a4a084906480647143804132404310
private theorem box8291_10_gram5_checked : box8291_10_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_10_gram5_run (by decide +kernel)

private def box8291_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram4_right.bind (run row8291Orientation.signs 32 0x72b5b2a5ba83b2437243a3607540834032406310431063a8a098b487b38783a68096a286407642a5908460845074a364806454a250a27690874083407230a310631082968096a286a08690868294a094908490647043904292616341804121404310))).map Grid.toRows)
private def box8291_10_gram6_run0 : Option (Grid 12) := box8291_10_gram6_run0Rows.map Grid.ofRows
private theorem box8291_10_gram6_run0_eq : (box8291_10_gram4_right.bind (run row8291Orientation.signs 32 0x72b5b2a5ba83b2437243a3607540834032406310431063a8a098b487b38783a68096a286407642a5908460845074a364806454a250a27690874083407230a310631082968096a286a08690868294a094908490647043904292616341804121404310)) = box8291_10_gram6_run0 := by decide +kernel

private def box8291_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram6_run0.bind (run row8291Orientation.signs 17 0x72b5b2a5ba83b2437243a3607540834032406310431063a8a098b487b38783a68096))).map Grid.toRows)
private def box8291_10_gram6_run32 : Option (Grid 12) := box8291_10_gram6_run32Rows.map Grid.ofRows
private theorem box8291_10_gram6_run32_eq : (box8291_10_gram6_run0.bind (run row8291Orientation.signs 17 0x72b5b2a5ba83b2437243a3607540834032406310431063a8a098b487b38783a68096)) = box8291_10_gram6_run32 := by decide +kernel

private theorem box8291_10_gram6_run : box8291_10_gram4_right.bind (run row8291Orientation.signs 49 0x72b5b2a5ba83b2437243a3607540834032406310431063a8a098b487b38783a68096a286407642a5908460845074a364806454a250a27690874083407230a310631082968096a286a08690868294a094908490647043904292616341804121404310) = box8291_10_gram6_run32 :=
  run_from_eq row8291Orientation.signs 32 17 0x72b5b2a5ba83b2437243a3607540834032406310431063a8a098b487b38783a68096a286407642a5908460845074a364806454a250a27690874083407230a310631082968096a286a08690868294a094908490647043904292616341804121404310 box8291_10_gram6_run0_eq (box8291_10_gram6_run32_eq)

def box8291_10_gram6 : Tree 12 := .close 49 0x72b5b2a5ba83b2437243a3607540834032406310431063a8a098b487b38783a68096a286407642a5908460845074a364806454a250a27690874083407230a310631082968096a286a08690868294a094908490647043904292616341804121404310
private theorem box8291_10_gram6_checked : box8291_10_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box8291_10_gram6_run (by decide +kernel)

def box8291_10_gram4 : Tree 12 := .split 3 0x908480a68062 0 4 (52653058778915) box8291_10_gram5 box8291_10_gram6
private theorem box8291_10_gram4_checked : box8291_10_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_10_gram4_run box8291_10_gram4_left_eq box8291_10_gram4_right_eq box8291_10_gram5_checked box8291_10_gram6_checked

def box8291_10_gram2 : Tree 12 := .split 3 0x904180413240 0 6 (69685450903131) box8291_10_gram3 box8291_10_gram4
private theorem box8291_10_gram2_checked : box8291_10_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_10_gram2_run box8291_10_gram2_left_eq box8291_10_gram2_right_eq box8291_10_gram3_checked box8291_10_gram4_checked

private def box8291_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram1_right.bind (run row8291Orientation.signs 32 0x65a885b785a6754354a25342652187903240214053b75397b38783a6a28642a5829454a251a280929542754293426342a14251429042926187907540a34083403240214082968096a28642a582947243704365a254a29042926180414031729032402140431060a8a28642a5829490848296a28642a58294704392618041403121404310a28642a5403143108296a28690a482949261a34140312140431040314310a04140314310))).map Grid.toRows)
private def box8291_10_gram7_run0 : Option (Grid 12) := box8291_10_gram7_run0Rows.map Grid.ofRows
private theorem box8291_10_gram7_run0_eq : (box8291_10_gram1_right.bind (run row8291Orientation.signs 32 0x65a885b785a6754354a25342652187903240214053b75397b38783a6a28642a5829454a251a280929542754293426342a14251429042926187907540a34083403240214082968096a28642a582947243704365a254a29042926180414031729032402140431060a8a28642a5829490848296a28642a58294704392618041403121404310a28642a5403143108296a28690a482949261a34140312140431040314310a04140314310)) = box8291_10_gram7_run0 := by decide +kernel

private def box8291_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram7_run0.bind (run row8291Orientation.signs 32 0x65a885b785a6754354a25342652187903240214053b75397b38783a6a28642a5829454a251a280929542754293426342a14251429042926187907540a34083403240214082968096a28642a582947243704365a254a29042926180414031729032402140431060a8))).map Grid.toRows)
private def box8291_10_gram7_run32 : Option (Grid 12) := box8291_10_gram7_run32Rows.map Grid.ofRows
private theorem box8291_10_gram7_run32_eq : (box8291_10_gram7_run0.bind (run row8291Orientation.signs 32 0x65a885b785a6754354a25342652187903240214053b75397b38783a6a28642a5829454a251a280929542754293426342a14251429042926187907540a34083403240214082968096a28642a582947243704365a254a29042926180414031729032402140431060a8)) = box8291_10_gram7_run32 := by decide +kernel

private def box8291_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram7_run32.bind (run row8291Orientation.signs 20 0x65a885b785a6754354a25342652187903240214053b75397b38783a6a28642a5829454a251a28092))).map Grid.toRows)
private def box8291_10_gram7_run64 : Option (Grid 12) := box8291_10_gram7_run64Rows.map Grid.ofRows
private theorem box8291_10_gram7_run64_eq : (box8291_10_gram7_run32.bind (run row8291Orientation.signs 20 0x65a885b785a6754354a25342652187903240214053b75397b38783a6a28642a5829454a251a28092)) = box8291_10_gram7_run64 := by decide +kernel

private theorem box8291_10_gram7_run : box8291_10_gram1_right.bind (run row8291Orientation.signs 84 0x65a885b785a6754354a25342652187903240214053b75397b38783a6a28642a5829454a251a280929542754293426342a14251429042926187907540a34083403240214082968096a28642a582947243704365a254a29042926180414031729032402140431060a8a28642a5829490848296a28642a58294704392618041403121404310a28642a5403143108296a28690a482949261a34140312140431040314310a04140314310) = box8291_10_gram7_run64 :=
  run_from_eq row8291Orientation.signs 32 52 0x65a885b785a6754354a25342652187903240214053b75397b38783a6a28642a5829454a251a280929542754293426342a14251429042926187907540a34083403240214082968096a28642a582947243704365a254a29042926180414031729032402140431060a8a28642a5829490848296a28642a58294704392618041403121404310a28642a5403143108296a28690a482949261a34140312140431040314310a04140314310 box8291_10_gram7_run0_eq (run_from_eq row8291Orientation.signs 32 20 0x65a885b785a6754354a25342652187903240214053b75397b38783a6a28642a5829454a251a280929542754293426342a14251429042926187907540a34083403240214082968096a28642a582947243704365a254a29042926180414031729032402140431060a8 box8291_10_gram7_run32_eq (box8291_10_gram7_run64_eq))

def box8291_10_gram7 : Tree 12 := .close 84 0x65a885b785a6754354a25342652187903240214053b75397b38783a6a28642a5829454a251a280929542754293426342a14251429042926187907540a34083403240214082968096a28642a582947243704365a254a29042926180414031729032402140431060a8a28642a5829490848296a28642a58294704392618041403121404310a28642a5403143108296a28690a482949261a34140312140431040314310a04140314310
private theorem box8291_10_gram7_checked : box8291_10_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box8291_10_gram7_run (by decide +kernel)

def box8291_10_gram1 : Tree 12 := .split 0 0x0 0 4 (80900398693581) box8291_10_gram2 box8291_10_gram7
private theorem box8291_10_gram1_checked : box8291_10_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_10_gram1_run box8291_10_gram1_left_eq box8291_10_gram1_right_eq box8291_10_gram2_checked box8291_10_gram7_checked

private def box8291_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram0_right.bind (run row8291Orientation.signs 2 0x50624061))).map Grid.toRows)
private def box8291_10_gram8_run0 : Option (Grid 12) := box8291_10_gram8_run0Rows.map Grid.ofRows
private theorem box8291_10_gram8_run0_eq : (box8291_10_gram0_right.bind (run row8291Orientation.signs 2 0x50624061)) = box8291_10_gram8_run0 := by decide +kernel

private theorem box8291_10_gram8_run : box8291_10_gram0_right.bind (run row8291Orientation.signs 2 0x50624061) = box8291_10_gram8_run0 :=
  box8291_10_gram8_run0_eq

private def box8291_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram8_run0 0 0 0 4 (76980131293530) false).map Grid.toRows)
private def box8291_10_gram8_left : Option (Grid 12) := box8291_10_gram8_leftRows.map Grid.ofRows
private theorem box8291_10_gram8_left_eq : splitChild? row8291Orientation.signs box8291_10_gram8_run0 0 0 0 4 (76980131293530) false = box8291_10_gram8_left := by decide +kernel

private def box8291_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram8_run0 0 0 0 4 (76980131293530) true).map Grid.toRows)
private def box8291_10_gram8_right : Option (Grid 12) := box8291_10_gram8_rightRows.map Grid.ofRows
private theorem box8291_10_gram8_right_eq : splitChild? row8291Orientation.signs box8291_10_gram8_run0 0 0 0 4 (76980131293530) true = box8291_10_gram8_right := by decide +kernel

private theorem box8291_10_gram9_run : box8291_10_gram8_left.bind (run row8291Orientation.signs 0 0x0) = box8291_10_gram8_left :=
  run_from_zero row8291Orientation.signs 0 box8291_10_gram8_left

private def box8291_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram8_left 0 0 0 6 (160244914980893) false).map Grid.toRows)
private def box8291_10_gram9_left : Option (Grid 12) := box8291_10_gram9_leftRows.map Grid.ofRows
private theorem box8291_10_gram9_left_eq : splitChild? row8291Orientation.signs box8291_10_gram8_left 0 0 0 6 (160244914980893) false = box8291_10_gram9_left := by decide +kernel

private def box8291_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram8_left 0 0 0 6 (160244914980893) true).map Grid.toRows)
private def box8291_10_gram9_right : Option (Grid 12) := box8291_10_gram9_rightRows.map Grid.ofRows
private theorem box8291_10_gram9_right_eq : splitChild? row8291Orientation.signs box8291_10_gram8_left 0 0 0 6 (160244914980893) true = box8291_10_gram9_right := by decide +kernel

private def box8291_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram9_left.bind (run row8291Orientation.signs 1 0x9062))).map Grid.toRows)
private def box8291_10_gram10_run0 : Option (Grid 12) := box8291_10_gram10_run0Rows.map Grid.ofRows
private theorem box8291_10_gram10_run0_eq : (box8291_10_gram9_left.bind (run row8291Orientation.signs 1 0x9062)) = box8291_10_gram10_run0 := by decide +kernel

private theorem box8291_10_gram10_run : box8291_10_gram9_left.bind (run row8291Orientation.signs 1 0x9062) = box8291_10_gram10_run0 :=
  box8291_10_gram10_run0_eq

private def box8291_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram10_run0 0 0 0 4 (50692925078890) false).map Grid.toRows)
private def box8291_10_gram10_left : Option (Grid 12) := box8291_10_gram10_leftRows.map Grid.ofRows
private theorem box8291_10_gram10_left_eq : splitChild? row8291Orientation.signs box8291_10_gram10_run0 0 0 0 4 (50692925078890) false = box8291_10_gram10_left := by decide +kernel

private def box8291_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram10_run0 0 0 0 4 (50692925078890) true).map Grid.toRows)
private def box8291_10_gram10_right : Option (Grid 12) := box8291_10_gram10_rightRows.map Grid.ofRows
private theorem box8291_10_gram10_right_eq : splitChild? row8291Orientation.signs box8291_10_gram10_run0 0 0 0 4 (50692925078890) true = box8291_10_gram10_right := by decide +kernel

private def box8291_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram10_left.bind (run row8291Orientation.signs 1 0x9041))).map Grid.toRows)
private def box8291_10_gram11_run0 : Option (Grid 12) := box8291_10_gram11_run0Rows.map Grid.ofRows
private theorem box8291_10_gram11_run0_eq : (box8291_10_gram10_left.bind (run row8291Orientation.signs 1 0x9041)) = box8291_10_gram11_run0 := by decide +kernel

private theorem box8291_10_gram11_run : box8291_10_gram10_left.bind (run row8291Orientation.signs 1 0x9041) = box8291_10_gram11_run0 :=
  box8291_10_gram11_run0_eq

private def box8291_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram11_run0 0 0 0 6 (137605048961452) false).map Grid.toRows)
private def box8291_10_gram11_left : Option (Grid 12) := box8291_10_gram11_leftRows.map Grid.ofRows
private theorem box8291_10_gram11_left_eq : splitChild? row8291Orientation.signs box8291_10_gram11_run0 0 0 0 6 (137605048961452) false = box8291_10_gram11_left := by decide +kernel

private def box8291_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram11_run0 0 0 0 6 (137605048961452) true).map Grid.toRows)
private def box8291_10_gram11_right : Option (Grid 12) := box8291_10_gram11_rightRows.map Grid.ofRows
private theorem box8291_10_gram11_right_eq : splitChild? row8291Orientation.signs box8291_10_gram11_run0 0 0 0 6 (137605048961452) true = box8291_10_gram11_right := by decide +kernel

private def box8291_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram11_left.bind (run row8291Orientation.signs 4 0x80a6a064a0949064))).map Grid.toRows)
private def box8291_10_gram12_run0 : Option (Grid 12) := box8291_10_gram12_run0Rows.map Grid.ofRows
private theorem box8291_10_gram12_run0_eq : (box8291_10_gram11_left.bind (run row8291Orientation.signs 4 0x80a6a064a0949064)) = box8291_10_gram12_run0 := by decide +kernel

private theorem box8291_10_gram12_run : box8291_10_gram11_left.bind (run row8291Orientation.signs 4 0x80a6a064a0949064) = box8291_10_gram12_run0 :=
  box8291_10_gram12_run0_eq

private def box8291_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram12_run0 0 0 0 4 (37549321971570) false).map Grid.toRows)
private def box8291_10_gram12_left : Option (Grid 12) := box8291_10_gram12_leftRows.map Grid.ofRows
private theorem box8291_10_gram12_left_eq : splitChild? row8291Orientation.signs box8291_10_gram12_run0 0 0 0 4 (37549321971570) false = box8291_10_gram12_left := by decide +kernel

private def box8291_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram12_run0 0 0 0 4 (37549321971570) true).map Grid.toRows)
private def box8291_10_gram12_right : Option (Grid 12) := box8291_10_gram12_rightRows.map Grid.ofRows
private theorem box8291_10_gram12_right_eq : splitChild? row8291Orientation.signs box8291_10_gram12_run0 0 0 0 4 (37549321971570) true = box8291_10_gram12_right := by decide +kernel

private def box8291_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram12_left.bind (run row8291Orientation.signs 12 0x70647043764074b887a976a97690a74090a4a06470434310))).map Grid.toRows)
private def box8291_10_gram13_run0 : Option (Grid 12) := box8291_10_gram13_run0Rows.map Grid.ofRows
private theorem box8291_10_gram13_run0_eq : (box8291_10_gram12_left.bind (run row8291Orientation.signs 12 0x70647043764074b887a976a97690a74090a4a06470434310)) = box8291_10_gram13_run0 := by decide +kernel

private theorem box8291_10_gram13_run : box8291_10_gram12_left.bind (run row8291Orientation.signs 12 0x70647043764074b887a976a97690a74090a4a06470434310) = box8291_10_gram13_run0 :=
  box8291_10_gram13_run0_eq

def box8291_10_gram13 : Tree 12 := .close 12 0x70647043764074b887a976a97690a74090a4a06470434310
private theorem box8291_10_gram13_checked : box8291_10_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box8291_10_gram13_run (by decide +kernel)

private def box8291_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram12_right.bind (run row8291Orientation.signs 18 0x742074b872a57064a780768087407540723054a8a2868294704350429261804121404310))).map Grid.toRows)
private def box8291_10_gram14_run0 : Option (Grid 12) := box8291_10_gram14_run0Rows.map Grid.ofRows
private theorem box8291_10_gram14_run0_eq : (box8291_10_gram12_right.bind (run row8291Orientation.signs 18 0x742074b872a57064a780768087407540723054a8a2868294704350429261804121404310)) = box8291_10_gram14_run0 := by decide +kernel

private theorem box8291_10_gram14_run : box8291_10_gram12_right.bind (run row8291Orientation.signs 18 0x742074b872a57064a780768087407540723054a8a2868294704350429261804121404310) = box8291_10_gram14_run0 :=
  box8291_10_gram14_run0_eq

def box8291_10_gram14 : Tree 12 := .close 18 0x742074b872a57064a780768087407540723054a8a2868294704350429261804121404310
private theorem box8291_10_gram14_checked : box8291_10_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box8291_10_gram14_run (by decide +kernel)

def box8291_10_gram12 : Tree 12 := .split 4 0x80a6a064a0949064 0 4 (37549321971570) box8291_10_gram13 box8291_10_gram14
private theorem box8291_10_gram12_checked : box8291_10_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box8291_10_gram12_run box8291_10_gram12_left_eq box8291_10_gram12_right_eq box8291_10_gram13_checked box8291_10_gram14_checked

private def box8291_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram11_right.bind (run row8291Orientation.signs 3 0x80a6a0645062))).map Grid.toRows)
private def box8291_10_gram15_run0 : Option (Grid 12) := box8291_10_gram15_run0Rows.map Grid.ofRows
private theorem box8291_10_gram15_run0_eq : (box8291_10_gram11_right.bind (run row8291Orientation.signs 3 0x80a6a0645062)) = box8291_10_gram15_run0 := by decide +kernel

private theorem box8291_10_gram15_run : box8291_10_gram11_right.bind (run row8291Orientation.signs 3 0x80a6a0645062) = box8291_10_gram15_run0 :=
  box8291_10_gram15_run0_eq

private def box8291_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram15_run0 0 0 0 4 (37549321971570) false).map Grid.toRows)
private def box8291_10_gram15_left : Option (Grid 12) := box8291_10_gram15_leftRows.map Grid.ofRows
private theorem box8291_10_gram15_left_eq : splitChild? row8291Orientation.signs box8291_10_gram15_run0 0 0 0 4 (37549321971570) false = box8291_10_gram15_left := by decide +kernel

private def box8291_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram15_run0 0 0 0 4 (37549321971570) true).map Grid.toRows)
private def box8291_10_gram15_right : Option (Grid 12) := box8291_10_gram15_rightRows.map Grid.ofRows
private theorem box8291_10_gram15_right_eq : splitChild? row8291Orientation.signs box8291_10_gram15_run0 0 0 0 4 (37549321971570) true = box8291_10_gram15_right := by decide +kernel

private def box8291_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram15_left.bind (run row8291Orientation.signs 11 0x8240806282408062824072307043a041804132404310))).map Grid.toRows)
private def box8291_10_gram16_run0 : Option (Grid 12) := box8291_10_gram16_run0Rows.map Grid.ofRows
private theorem box8291_10_gram16_run0_eq : (box8291_10_gram15_left.bind (run row8291Orientation.signs 11 0x8240806282408062824072307043a041804132404310)) = box8291_10_gram16_run0 := by decide +kernel

private theorem box8291_10_gram16_run : box8291_10_gram15_left.bind (run row8291Orientation.signs 11 0x8240806282408062824072307043a041804132404310) = box8291_10_gram16_run0 :=
  box8291_10_gram16_run0_eq

private def box8291_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram16_run0 0 0 0 6 (148924981971172) false).map Grid.toRows)
private def box8291_10_gram16_left : Option (Grid 12) := box8291_10_gram16_leftRows.map Grid.ofRows
private theorem box8291_10_gram16_left_eq : splitChild? row8291Orientation.signs box8291_10_gram16_run0 0 0 0 6 (148924981971172) false = box8291_10_gram16_left := by decide +kernel

private def box8291_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram16_run0 0 0 0 6 (148924981971172) true).map Grid.toRows)
private def box8291_10_gram16_right : Option (Grid 12) := box8291_10_gram16_rightRows.map Grid.ofRows
private theorem box8291_10_gram16_right_eq : splitChild? row8291Orientation.signs box8291_10_gram16_run0 0 0 0 6 (148924981971172) true = box8291_10_gram16_right := by decide +kernel

private def box8291_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram16_left.bind (run row8291Orientation.signs 9 0x50a885b7754087a950a254a0a740a286a064))).map Grid.toRows)
private def box8291_10_gram17_run0 : Option (Grid 12) := box8291_10_gram17_run0Rows.map Grid.ofRows
private theorem box8291_10_gram17_run0_eq : (box8291_10_gram16_left.bind (run row8291Orientation.signs 9 0x50a885b7754087a950a254a0a740a286a064)) = box8291_10_gram17_run0 := by decide +kernel

private theorem box8291_10_gram17_run : box8291_10_gram16_left.bind (run row8291Orientation.signs 9 0x50a885b7754087a950a254a0a740a286a064) = box8291_10_gram17_run0 :=
  box8291_10_gram17_run0_eq

def box8291_10_gram17 : Tree 12 := .close 9 0x50a885b7754087a950a254a0a740a286a064
private theorem box8291_10_gram17_checked : box8291_10_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box8291_10_gram17_run (by decide +kernel)

private def box8291_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram16_right.bind (run row8291Orientation.signs 32 0x745274507540724075b885b785a642a57054704354a250a2a042653285a075403240432087a953b7a28642a5829465a254a250a2a7928062b3426342b4807540824072403240b0978096a286b2a542a58294a09454a250a2b052904250428240a098a286928642a590848240a28680628240532080a6a064806250626320))).map Grid.toRows)
private def box8291_10_gram18_run0 : Option (Grid 12) := box8291_10_gram18_run0Rows.map Grid.ofRows
private theorem box8291_10_gram18_run0_eq : (box8291_10_gram16_right.bind (run row8291Orientation.signs 32 0x745274507540724075b885b785a642a57054704354a250a2a042653285a075403240432087a953b7a28642a5829465a254a250a2a7928062b3426342b4807540824072403240b0978096a286b2a542a58294a09454a250a2b052904250428240a098a286928642a590848240a28680628240532080a6a064806250626320)) = box8291_10_gram18_run0 := by decide +kernel

private def box8291_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram18_run0.bind (run row8291Orientation.signs 31 0x745274507540724075b885b785a642a57054704354a250a2a042653285a075403240432087a953b7a28642a5829465a254a250a2a7928062b3426342b480))).map Grid.toRows)
private def box8291_10_gram18_run32 : Option (Grid 12) := box8291_10_gram18_run32Rows.map Grid.ofRows
private theorem box8291_10_gram18_run32_eq : (box8291_10_gram18_run0.bind (run row8291Orientation.signs 31 0x745274507540724075b885b785a642a57054704354a250a2a042653285a075403240432087a953b7a28642a5829465a254a250a2a7928062b3426342b480)) = box8291_10_gram18_run32 := by decide +kernel

private theorem box8291_10_gram18_run : box8291_10_gram16_right.bind (run row8291Orientation.signs 63 0x745274507540724075b885b785a642a57054704354a250a2a042653285a075403240432087a953b7a28642a5829465a254a250a2a7928062b3426342b4807540824072403240b0978096a286b2a542a58294a09454a250a2b052904250428240a098a286928642a590848240a28680628240532080a6a064806250626320) = box8291_10_gram18_run32 :=
  run_from_eq row8291Orientation.signs 32 31 0x745274507540724075b885b785a642a57054704354a250a2a042653285a075403240432087a953b7a28642a5829465a254a250a2a7928062b3426342b4807540824072403240b0978096a286b2a542a58294a09454a250a2b052904250428240a098a286928642a590848240a28680628240532080a6a064806250626320 box8291_10_gram18_run0_eq (box8291_10_gram18_run32_eq)

def box8291_10_gram18 : Tree 12 := .close 63 0x745274507540724075b885b785a642a57054704354a250a2a042653285a075403240432087a953b7a28642a5829465a254a250a2a7928062b3426342b4807540824072403240b0978096a286b2a542a58294a09454a250a2b052904250428240a098a286928642a590848240a28680628240532080a6a064806250626320
private theorem box8291_10_gram18_checked : box8291_10_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box8291_10_gram18_run (by decide +kernel)

def box8291_10_gram16 : Tree 12 := .split 11 0x8240806282408062824072307043a041804132404310 0 6 (148924981971172) box8291_10_gram17 box8291_10_gram18
private theorem box8291_10_gram16_checked : box8291_10_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box8291_10_gram16_run box8291_10_gram16_left_eq box8291_10_gram16_right_eq box8291_10_gram17_checked box8291_10_gram18_checked

private def box8291_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram15_right.bind (run row8291Orientation.signs 32 0x54305420431050a8a09885b753b7b38783a680a54075a09463745074704354a280625062b3429042b4807540a34083408240324087a976a974b865a885b7b097b987a286928642a5507454a2a7928062b0527540824087a9a28690845074b24354a2a79280627621824072407230632080a6a2868294a0647043806282919261324021404310))).map Grid.toRows)
private def box8291_10_gram19_run0 : Option (Grid 12) := box8291_10_gram19_run0Rows.map Grid.ofRows
private theorem box8291_10_gram19_run0_eq : (box8291_10_gram15_right.bind (run row8291Orientation.signs 32 0x54305420431050a8a09885b753b7b38783a680a54075a09463745074704354a280625062b3429042b4807540a34083408240324087a976a974b865a885b7b097b987a286928642a5507454a2a7928062b0527540824087a9a28690845074b24354a2a79280627621824072407230632080a6a2868294a0647043806282919261324021404310)) = box8291_10_gram19_run0 := by decide +kernel

private def box8291_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram19_run0.bind (run row8291Orientation.signs 32 0x54305420431050a8a09885b753b7b38783a680a54075a09463745074704354a280625062b3429042b4807540a34083408240324087a976a974b865a885b7b097b987a2869286))).map Grid.toRows)
private def box8291_10_gram19_run32 : Option (Grid 12) := box8291_10_gram19_run32Rows.map Grid.ofRows
private theorem box8291_10_gram19_run32_eq : (box8291_10_gram19_run0.bind (run row8291Orientation.signs 32 0x54305420431050a8a09885b753b7b38783a680a54075a09463745074704354a280625062b3429042b4807540a34083408240324087a976a974b865a885b7b097b987a2869286)) = box8291_10_gram19_run32 := by decide +kernel

private def box8291_10_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram19_run32.bind (run row8291Orientation.signs 3 0x543054204310))).map Grid.toRows)
private def box8291_10_gram19_run64 : Option (Grid 12) := box8291_10_gram19_run64Rows.map Grid.ofRows
private theorem box8291_10_gram19_run64_eq : (box8291_10_gram19_run32.bind (run row8291Orientation.signs 3 0x543054204310)) = box8291_10_gram19_run64 := by decide +kernel

private theorem box8291_10_gram19_run : box8291_10_gram15_right.bind (run row8291Orientation.signs 67 0x54305420431050a8a09885b753b7b38783a680a54075a09463745074704354a280625062b3429042b4807540a34083408240324087a976a974b865a885b7b097b987a286928642a5507454a2a7928062b0527540824087a9a28690845074b24354a2a79280627621824072407230632080a6a2868294a0647043806282919261324021404310) = box8291_10_gram19_run64 :=
  run_from_eq row8291Orientation.signs 32 35 0x54305420431050a8a09885b753b7b38783a680a54075a09463745074704354a280625062b3429042b4807540a34083408240324087a976a974b865a885b7b097b987a286928642a5507454a2a7928062b0527540824087a9a28690845074b24354a2a79280627621824072407230632080a6a2868294a0647043806282919261324021404310 box8291_10_gram19_run0_eq (run_from_eq row8291Orientation.signs 32 3 0x54305420431050a8a09885b753b7b38783a680a54075a09463745074704354a280625062b3429042b4807540a34083408240324087a976a974b865a885b7b097b987a2869286 box8291_10_gram19_run32_eq (box8291_10_gram19_run64_eq))

def box8291_10_gram19 : Tree 12 := .close 67 0x54305420431050a8a09885b753b7b38783a680a54075a09463745074704354a280625062b3429042b4807540a34083408240324087a976a974b865a885b7b097b987a286928642a5507454a2a7928062b0527540824087a9a28690845074b24354a2a79280627621824072407230632080a6a2868294a0647043806282919261324021404310
private theorem box8291_10_gram19_checked : box8291_10_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box8291_10_gram19_run (by decide +kernel)

def box8291_10_gram15 : Tree 12 := .split 3 0x80a6a0645062 0 4 (37549321971570) box8291_10_gram16 box8291_10_gram19
private theorem box8291_10_gram15_checked : box8291_10_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box8291_10_gram15_run box8291_10_gram15_left_eq box8291_10_gram15_right_eq box8291_10_gram16_checked box8291_10_gram19_checked

def box8291_10_gram11 : Tree 12 := .split 1 0x9041 0 6 (137605048961452) box8291_10_gram12 box8291_10_gram15
private theorem box8291_10_gram11_checked : box8291_10_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box8291_10_gram11_run box8291_10_gram11_left_eq box8291_10_gram11_right_eq box8291_10_gram12_checked box8291_10_gram15_checked

private def box8291_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram10_right.bind (run row8291Orientation.signs 32 0x80a5a0958095a0859085507454a25062859095a865a885b7a28642a595a48294754087a9a286507454a2a792506265a885b78296a286926175407240214087a9829642a58294507454a250a2a7929261754072402140a098a28642a58294507454a250a280629042a0988296a28642a58294904292612140a28642a572308296a286829490847043806282919261a041804121404310))).map Grid.toRows)
private def box8291_10_gram20_run0 : Option (Grid 12) := box8291_10_gram20_run0Rows.map Grid.ofRows
private theorem box8291_10_gram20_run0_eq : (box8291_10_gram10_right.bind (run row8291Orientation.signs 32 0x80a5a0958095a0859085507454a25062859095a865a885b7a28642a595a48294754087a9a286507454a2a792506265a885b78296a286926175407240214087a9829642a58294507454a250a2a7929261754072402140a098a28642a58294507454a250a280629042a0988296a28642a58294904292612140a28642a572308296a286829490847043806282919261a041804121404310)) = box8291_10_gram20_run0 := by decide +kernel

private def box8291_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram20_run0.bind (run row8291Orientation.signs 32 0x80a5a0958095a0859085507454a25062859095a865a885b7a28642a595a48294754087a9a286507454a2a792506265a885b78296a286926175407240214087a9829642a58294507454a250a2a7929261754072402140))).map Grid.toRows)
private def box8291_10_gram20_run32 : Option (Grid 12) := box8291_10_gram20_run32Rows.map Grid.ofRows
private theorem box8291_10_gram20_run32_eq : (box8291_10_gram20_run0.bind (run row8291Orientation.signs 32 0x80a5a0958095a0859085507454a25062859095a865a885b7a28642a595a48294754087a9a286507454a2a792506265a885b78296a286926175407240214087a9829642a58294507454a250a2a7929261754072402140)) = box8291_10_gram20_run32 := by decide +kernel

private def box8291_10_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram20_run32.bind (run row8291Orientation.signs 11 0x80a5a0958095a0859085507454a25062859095a865a8))).map Grid.toRows)
private def box8291_10_gram20_run64 : Option (Grid 12) := box8291_10_gram20_run64Rows.map Grid.ofRows
private theorem box8291_10_gram20_run64_eq : (box8291_10_gram20_run32.bind (run row8291Orientation.signs 11 0x80a5a0958095a0859085507454a25062859095a865a8)) = box8291_10_gram20_run64 := by decide +kernel

private theorem box8291_10_gram20_run : box8291_10_gram10_right.bind (run row8291Orientation.signs 75 0x80a5a0958095a0859085507454a25062859095a865a885b7a28642a595a48294754087a9a286507454a2a792506265a885b78296a286926175407240214087a9829642a58294507454a250a2a7929261754072402140a098a28642a58294507454a250a280629042a0988296a28642a58294904292612140a28642a572308296a286829490847043806282919261a041804121404310) = box8291_10_gram20_run64 :=
  run_from_eq row8291Orientation.signs 32 43 0x80a5a0958095a0859085507454a25062859095a865a885b7a28642a595a48294754087a9a286507454a2a792506265a885b78296a286926175407240214087a9829642a58294507454a250a2a7929261754072402140a098a28642a58294507454a250a280629042a0988296a28642a58294904292612140a28642a572308296a286829490847043806282919261a041804121404310 box8291_10_gram20_run0_eq (run_from_eq row8291Orientation.signs 32 11 0x80a5a0958095a0859085507454a25062859095a865a885b7a28642a595a48294754087a9a286507454a2a792506265a885b78296a286926175407240214087a9829642a58294507454a250a2a7929261754072402140 box8291_10_gram20_run32_eq (box8291_10_gram20_run64_eq))

def box8291_10_gram20 : Tree 12 := .close 75 0x80a5a0958095a0859085507454a25062859095a865a885b7a28642a595a48294754087a9a286507454a2a792506265a885b78296a286926175407240214087a9829642a58294507454a250a2a7929261754072402140a098a28642a58294507454a250a280629042a0988296a28642a58294904292612140a28642a572308296a286829490847043806282919261a041804121404310
private theorem box8291_10_gram20_checked : box8291_10_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box8291_10_gram20_run (by decide +kernel)

def box8291_10_gram10 : Tree 12 := .split 1 0x9062 0 4 (50692925078890) box8291_10_gram11 box8291_10_gram20
private theorem box8291_10_gram10_checked : box8291_10_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box8291_10_gram10_run box8291_10_gram10_left_eq box8291_10_gram10_right_eq box8291_10_gram11_checked box8291_10_gram20_checked

private def box8291_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram9_right.bind (run row8291Orientation.signs 32 0x54a0542042a540a550a454a250a24062a042a28642a5826440628290a28642a58294906280626042a28642a582948290a28642a5809490628290a2869286906282909286908482a0a09880a68094a0649062))).map Grid.toRows)
private def box8291_10_gram21_run0 : Option (Grid 12) := box8291_10_gram21_run0Rows.map Grid.ofRows
private theorem box8291_10_gram21_run0_eq : (box8291_10_gram9_right.bind (run row8291Orientation.signs 32 0x54a0542042a540a550a454a250a24062a042a28642a5826440628290a28642a58294906280626042a28642a582948290a28642a5809490628290a2869286906282909286908482a0a09880a68094a0649062)) = box8291_10_gram21_run0 := by decide +kernel

private def box8291_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram21_run0.bind (run row8291Orientation.signs 9 0x54a0542042a540a550a454a250a24062a042))).map Grid.toRows)
private def box8291_10_gram21_run32 : Option (Grid 12) := box8291_10_gram21_run32Rows.map Grid.ofRows
private theorem box8291_10_gram21_run32_eq : (box8291_10_gram21_run0.bind (run row8291Orientation.signs 9 0x54a0542042a540a550a454a250a24062a042)) = box8291_10_gram21_run32 := by decide +kernel

private theorem box8291_10_gram21_run : box8291_10_gram9_right.bind (run row8291Orientation.signs 41 0x54a0542042a540a550a454a250a24062a042a28642a5826440628290a28642a58294906280626042a28642a582948290a28642a5809490628290a2869286906282909286908482a0a09880a68094a0649062) = box8291_10_gram21_run32 :=
  run_from_eq row8291Orientation.signs 32 9 0x54a0542042a540a550a454a250a24062a042a28642a5826440628290a28642a58294906280626042a28642a582948290a28642a5809490628290a2869286906282909286908482a0a09880a68094a0649062 box8291_10_gram21_run0_eq (box8291_10_gram21_run32_eq)

def box8291_10_gram21 : Tree 12 := .close 41 0x54a0542042a540a550a454a250a24062a042a28642a5826440628290a28642a58294906280626042a28642a582948290a28642a5809490628290a2869286906282909286908482a0a09880a68094a0649062
private theorem box8291_10_gram21_checked : box8291_10_gram21.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box8291_10_gram21_run (by decide +kernel)

def box8291_10_gram9 : Tree 12 := .split 0 0x0 0 6 (160244914980893) box8291_10_gram10 box8291_10_gram21
private theorem box8291_10_gram9_checked : box8291_10_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box8291_10_gram9_run box8291_10_gram9_left_eq box8291_10_gram9_right_eq box8291_10_gram10_checked box8291_10_gram21_checked

private def box8291_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram8_right.bind (run row8291Orientation.signs 32 0x95a885b7a286b2a542a595a491a482945074b073b24354a251a28062b052a142514260429261879075403240214085a953b7b487b38783a68296a286b2a542a595a48294507454a250a280626042926140319521879075408340634021408296a286a08642a582945074704354a250a280625142604292612140a31043108296a286a08642a5829454a2806260429261214053208296a28642a582949261403121408296a28642a58294926121404310a28642a582949261403121404310a28642a582949261403121404310a28642a5403182904310a2868294926140312140431090844031431080a6809490626042a04140314310))).map Grid.toRows)
private def box8291_10_gram22_run0 : Option (Grid 12) := box8291_10_gram22_run0Rows.map Grid.ofRows
private theorem box8291_10_gram22_run0_eq : (box8291_10_gram8_right.bind (run row8291Orientation.signs 32 0x95a885b7a286b2a542a595a491a482945074b073b24354a251a28062b052a142514260429261879075403240214085a953b7b487b38783a68296a286b2a542a595a48294507454a250a280626042926140319521879075408340634021408296a286a08642a582945074704354a250a280625142604292612140a31043108296a286a08642a5829454a2806260429261214053208296a28642a582949261403121408296a28642a58294926121404310a28642a582949261403121404310a28642a582949261403121404310a28642a5403182904310a2868294926140312140431090844031431080a6809490626042a04140314310)) = box8291_10_gram22_run0 := by decide +kernel

private def box8291_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram22_run0.bind (run row8291Orientation.signs 32 0x95a885b7a286b2a542a595a491a482945074b073b24354a251a28062b052a142514260429261879075403240214085a953b7b487b38783a68296a286b2a542a595a48294507454a250a280626042926140319521879075408340634021408296a286a08642a582945074704354a250a280625142604292612140a31043108296a286a08642a5829454a2806260429261214053208296a28642a582949261403121408296a28642a58294926121404310a28642a58294))).map Grid.toRows)
private def box8291_10_gram22_run32 : Option (Grid 12) := box8291_10_gram22_run32Rows.map Grid.ofRows
private theorem box8291_10_gram22_run32_eq : (box8291_10_gram22_run0.bind (run row8291Orientation.signs 32 0x95a885b7a286b2a542a595a491a482945074b073b24354a251a28062b052a142514260429261879075403240214085a953b7b487b38783a68296a286b2a542a595a48294507454a250a280626042926140319521879075408340634021408296a286a08642a582945074704354a250a280625142604292612140a31043108296a286a08642a5829454a2806260429261214053208296a28642a582949261403121408296a28642a58294926121404310a28642a58294)) = box8291_10_gram22_run32 := by decide +kernel

private def box8291_10_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram22_run32.bind (run row8291Orientation.signs 32 0x95a885b7a286b2a542a595a491a482945074b073b24354a251a28062b052a142514260429261879075403240214085a953b7b487b38783a68296a286b2a542a595a48294507454a250a280626042926140319521879075408340634021408296a286a08642a582945074704354a250a2806251426042))).map Grid.toRows)
private def box8291_10_gram22_run64 : Option (Grid 12) := box8291_10_gram22_run64Rows.map Grid.ofRows
private theorem box8291_10_gram22_run64_eq : (box8291_10_gram22_run32.bind (run row8291Orientation.signs 32 0x95a885b7a286b2a542a595a491a482945074b073b24354a251a28062b052a142514260429261879075403240214085a953b7b487b38783a68296a286b2a542a595a48294507454a250a280626042926140319521879075408340634021408296a286a08642a582945074704354a250a2806251426042)) = box8291_10_gram22_run64 := by decide +kernel

private def box8291_10_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram22_run64.bind (run row8291Orientation.signs 27 0x95a885b7a286b2a542a595a491a482945074b073b24354a251a28062b052a142514260429261879075403240214085a953b7b487b387))).map Grid.toRows)
private def box8291_10_gram22_run96 : Option (Grid 12) := box8291_10_gram22_run96Rows.map Grid.ofRows
private theorem box8291_10_gram22_run96_eq : (box8291_10_gram22_run64.bind (run row8291Orientation.signs 27 0x95a885b7a286b2a542a595a491a482945074b073b24354a251a28062b052a142514260429261879075403240214085a953b7b487b387)) = box8291_10_gram22_run96 := by decide +kernel

private theorem box8291_10_gram22_run : box8291_10_gram8_right.bind (run row8291Orientation.signs 123 0x95a885b7a286b2a542a595a491a482945074b073b24354a251a28062b052a142514260429261879075403240214085a953b7b487b38783a68296a286b2a542a595a48294507454a250a280626042926140319521879075408340634021408296a286a08642a582945074704354a250a280625142604292612140a31043108296a286a08642a5829454a2806260429261214053208296a28642a582949261403121408296a28642a58294926121404310a28642a582949261403121404310a28642a582949261403121404310a28642a5403182904310a2868294926140312140431090844031431080a6809490626042a04140314310) = box8291_10_gram22_run96 :=
  run_from_eq row8291Orientation.signs 32 91 0x95a885b7a286b2a542a595a491a482945074b073b24354a251a28062b052a142514260429261879075403240214085a953b7b487b38783a68296a286b2a542a595a48294507454a250a280626042926140319521879075408340634021408296a286a08642a582945074704354a250a280625142604292612140a31043108296a286a08642a5829454a2806260429261214053208296a28642a582949261403121408296a28642a58294926121404310a28642a582949261403121404310a28642a582949261403121404310a28642a5403182904310a2868294926140312140431090844031431080a6809490626042a04140314310 box8291_10_gram22_run0_eq (run_from_eq row8291Orientation.signs 32 59 0x95a885b7a286b2a542a595a491a482945074b073b24354a251a28062b052a142514260429261879075403240214085a953b7b487b38783a68296a286b2a542a595a48294507454a250a280626042926140319521879075408340634021408296a286a08642a582945074704354a250a280625142604292612140a31043108296a286a08642a5829454a2806260429261214053208296a28642a582949261403121408296a28642a58294926121404310a28642a58294 box8291_10_gram22_run32_eq (run_from_eq row8291Orientation.signs 32 27 0x95a885b7a286b2a542a595a491a482945074b073b24354a251a28062b052a142514260429261879075403240214085a953b7b487b38783a68296a286b2a542a595a48294507454a250a280626042926140319521879075408340634021408296a286a08642a582945074704354a250a2806251426042 box8291_10_gram22_run64_eq (box8291_10_gram22_run96_eq)))

private def box8291_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram22_run96 0 0 0 4 (94727886097597) false).map Grid.toRows)
private def box8291_10_gram22_left : Option (Grid 12) := box8291_10_gram22_leftRows.map Grid.ofRows
private theorem box8291_10_gram22_left_eq : splitChild? row8291Orientation.signs box8291_10_gram22_run96 0 0 0 4 (94727886097597) false = box8291_10_gram22_left := by decide +kernel

private def box8291_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_10_gram22_run96 0 0 0 4 (94727886097597) true).map Grid.toRows)
private def box8291_10_gram22_right : Option (Grid 12) := box8291_10_gram22_rightRows.map Grid.ofRows
private theorem box8291_10_gram22_right_eq : splitChild? row8291Orientation.signs box8291_10_gram22_run96 0 0 0 4 (94727886097597) true = box8291_10_gram22_right := by decide +kernel

private def box8291_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram22_left.bind (run row8291Orientation.signs 19 0x80b7b095908450747543704354a25092b052534290425042926180419521b980324021404310))).map Grid.toRows)
private def box8291_10_gram23_run0 : Option (Grid 12) := box8291_10_gram23_run0Rows.map Grid.ofRows
private theorem box8291_10_gram23_run0_eq : (box8291_10_gram22_left.bind (run row8291Orientation.signs 19 0x80b7b095908450747543704354a25092b052534290425042926180419521b980324021404310)) = box8291_10_gram23_run0 := by decide +kernel

private theorem box8291_10_gram23_run : box8291_10_gram22_left.bind (run row8291Orientation.signs 19 0x80b7b095908450747543704354a25092b052534290425042926180419521b980324021404310) = box8291_10_gram23_run0 :=
  box8291_10_gram23_run0_eq

def box8291_10_gram23 : Tree 12 := .close 19 0x80b7b095908450747543704354a25092b052534290425042926180419521b980324021404310
private theorem box8291_10_gram23_checked : box8291_10_gram23.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box8291_10_gram23_run (by decide +kernel)

private def box8291_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_10_gram22_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_10_gram24_run0 : Option (Grid 12) := box8291_10_gram24_run0Rows.map Grid.ofRows
private theorem box8291_10_gram24_run0_eq : (box8291_10_gram22_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_10_gram24_run0 := by decide +kernel

private theorem box8291_10_gram24_run : box8291_10_gram22_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_10_gram24_run0 :=
  box8291_10_gram24_run0_eq

def box8291_10_gram24 : Tree 12 := .close 1 0x6140
private theorem box8291_10_gram24_checked : box8291_10_gram24.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box8291_10_gram24_run (by decide +kernel)

def box8291_10_gram22 : Tree 12 := .split 123 0x95a885b7a286b2a542a595a491a482945074b073b24354a251a28062b052a142514260429261879075403240214085a953b7b487b38783a68296a286b2a542a595a48294507454a250a280626042926140319521879075408340634021408296a286a08642a582945074704354a250a280625142604292612140a31043108296a286a08642a5829454a2806260429261214053208296a28642a582949261403121408296a28642a58294926121404310a28642a582949261403121404310a28642a582949261403121404310a28642a5403182904310a2868294926140312140431090844031431080a6809490626042a04140314310 0 4 (94727886097597) box8291_10_gram23 box8291_10_gram24
private theorem box8291_10_gram22_checked : box8291_10_gram22.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box8291_10_gram22_run box8291_10_gram22_left_eq box8291_10_gram22_right_eq box8291_10_gram23_checked box8291_10_gram24_checked

def box8291_10_gram8 : Tree 12 := .split 2 0x50624061 0 4 (76980131293530) box8291_10_gram9 box8291_10_gram22
private theorem box8291_10_gram8_checked : box8291_10_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_10_gram8_run box8291_10_gram8_left_eq box8291_10_gram8_right_eq box8291_10_gram9_checked box8291_10_gram22_checked

def box8291_10_gram0 : Tree 12 := .split 18 0x4371b96470314021321087a9b4a892a682a6a28651a4b374a864b25471438341a0412140 0 6 (114965182942012) box8291_10_gram1 box8291_10_gram8
private theorem box8291_10_gram0_checked : box8291_10_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_10_start = true :=
  Tree.checkToFrom_split_eq box8291_10_gram0_run box8291_10_gram0_left_eq box8291_10_gram0_right_eq box8291_10_gram1_checked box8291_10_gram8_checked

def box8291_10 : CoherenceTree 12 := .box box8291_10_gram0

theorem box8291_10_checked : box8291_10.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box8291_10_gram0)
    box8291_10_start_eq box8291_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8291_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box8291_9_start : Option (Grid 12) := box8291_9_startRows.map Grid.ofRows
private theorem box8291_9_start_eq : (some (angleStart row8291Pattern row8291Cuts (207112806300908, 207482242207841))) = box8291_9_start := by decide +kernel

private def box8291_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_start.bind (run row8291Orientation.signs 19 0x703140212140321087a9b4a892a682a6a28675b451a4a864b254714343718341a04140212140))).map Grid.toRows)
private def box8291_9_gram0_run0 : Option (Grid 12) := box8291_9_gram0_run0Rows.map Grid.ofRows
private theorem box8291_9_gram0_run0_eq : (box8291_9_start.bind (run row8291Orientation.signs 19 0x703140212140321087a9b4a892a682a6a28675b451a4a864b254714343718341a04140212140)) = box8291_9_gram0_run0 := by decide +kernel

private theorem box8291_9_gram0_run : box8291_9_start.bind (run row8291Orientation.signs 19 0x703140212140321087a9b4a892a682a6a28675b451a4a864b254714343718341a04140212140) = box8291_9_gram0_run0 :=
  box8291_9_gram0_run0_eq

private def box8291_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram0_run0 0 0 0 6 (114872357371953) false).map Grid.toRows)
private def box8291_9_gram0_left : Option (Grid 12) := box8291_9_gram0_leftRows.map Grid.ofRows
private theorem box8291_9_gram0_left_eq : splitChild? row8291Orientation.signs box8291_9_gram0_run0 0 0 0 6 (114872357371953) false = box8291_9_gram0_left := by decide +kernel

private def box8291_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram0_run0 0 0 0 6 (114872357371953) true).map Grid.toRows)
private def box8291_9_gram0_right : Option (Grid 12) := box8291_9_gram0_rightRows.map Grid.ofRows
private theorem box8291_9_gram0_right_eq : splitChild? row8291Orientation.signs box8291_9_gram0_run0 0 0 0 6 (114872357371953) true = box8291_9_gram0_right := by decide +kernel

private theorem box8291_9_gram1_run : box8291_9_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_9_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_9_gram0_left

private def box8291_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram0_left 0 0 0 4 (80480235959032) false).map Grid.toRows)
private def box8291_9_gram1_left : Option (Grid 12) := box8291_9_gram1_leftRows.map Grid.ofRows
private theorem box8291_9_gram1_left_eq : splitChild? row8291Orientation.signs box8291_9_gram0_left 0 0 0 4 (80480235959032) false = box8291_9_gram1_left := by decide +kernel

private def box8291_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram0_left 0 0 0 4 (80480235959032) true).map Grid.toRows)
private def box8291_9_gram1_right : Option (Grid 12) := box8291_9_gram1_rightRows.map Grid.ofRows
private theorem box8291_9_gram1_right_eq : splitChild? row8291Orientation.signs box8291_9_gram0_left 0 0 0 4 (80480235959032) true = box8291_9_gram1_right := by decide +kernel

private def box8291_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240))).map Grid.toRows)
private def box8291_9_gram2_run0 : Option (Grid 12) := box8291_9_gram2_run0Rows.map Grid.ofRows
private theorem box8291_9_gram2_run0_eq : (box8291_9_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240)) = box8291_9_gram2_run0 := by decide +kernel

private theorem box8291_9_gram2_run : box8291_9_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240) = box8291_9_gram2_run0 :=
  box8291_9_gram2_run0_eq

private def box8291_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram2_run0 0 0 0 6 (69094882116933) false).map Grid.toRows)
private def box8291_9_gram2_left : Option (Grid 12) := box8291_9_gram2_leftRows.map Grid.ofRows
private theorem box8291_9_gram2_left_eq : splitChild? row8291Orientation.signs box8291_9_gram2_run0 0 0 0 6 (69094882116933) false = box8291_9_gram2_left := by decide +kernel

private def box8291_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram2_run0 0 0 0 6 (69094882116933) true).map Grid.toRows)
private def box8291_9_gram2_right : Option (Grid 12) := box8291_9_gram2_rightRows.map Grid.ofRows
private theorem box8291_9_gram2_right_eq : splitChild? row8291Orientation.signs box8291_9_gram2_run0 0 0 0 6 (69094882116933) true = box8291_9_gram2_right := by decide +kernel

private def box8291_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram2_left.bind (run row8291Orientation.signs 10 0x64306310431060a880a640a6a096a08690646320))).map Grid.toRows)
private def box8291_9_gram3_run0 : Option (Grid 12) := box8291_9_gram3_run0Rows.map Grid.ofRows
private theorem box8291_9_gram3_run0_eq : (box8291_9_gram2_left.bind (run row8291Orientation.signs 10 0x64306310431060a880a640a6a096a08690646320)) = box8291_9_gram3_run0 := by decide +kernel

private theorem box8291_9_gram3_run : box8291_9_gram2_left.bind (run row8291Orientation.signs 10 0x64306310431060a880a640a6a096a08690646320) = box8291_9_gram3_run0 :=
  box8291_9_gram3_run0_eq

def box8291_9_gram3 : Tree 12 := .close 10 0x64306310431060a880a640a6a096a08690646320
private theorem box8291_9_gram3_checked : box8291_9_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_9_gram3_run (by decide +kernel)

private def box8291_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram2_right.bind (run row8291Orientation.signs 1 0x8062))).map Grid.toRows)
private def box8291_9_gram4_run0 : Option (Grid 12) := box8291_9_gram4_run0Rows.map Grid.ofRows
private theorem box8291_9_gram4_run0_eq : (box8291_9_gram2_right.bind (run row8291Orientation.signs 1 0x8062)) = box8291_9_gram4_run0 := by decide +kernel

private theorem box8291_9_gram4_run : box8291_9_gram2_right.bind (run row8291Orientation.signs 1 0x8062) = box8291_9_gram4_run0 :=
  box8291_9_gram4_run0_eq

private def box8291_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram4_run0 0 0 0 4 (51898821410473) false).map Grid.toRows)
private def box8291_9_gram4_left : Option (Grid 12) := box8291_9_gram4_leftRows.map Grid.ofRows
private theorem box8291_9_gram4_left_eq : splitChild? row8291Orientation.signs box8291_9_gram4_run0 0 0 0 4 (51898821410473) false = box8291_9_gram4_left := by decide +kernel

private def box8291_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram4_run0 0 0 0 4 (51898821410473) true).map Grid.toRows)
private def box8291_9_gram4_right : Option (Grid 12) := box8291_9_gram4_rightRows.map Grid.ofRows
private theorem box8291_9_gram4_right_eq : splitChild? row8291Orientation.signs box8291_9_gram4_run0 0 0 0 4 (51898821410473) true = box8291_9_gram4_right := by decide +kernel

private def box8291_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram4_left.bind (run row8291Orientation.signs 32 0x431043b8b38783a6a37640767083a76376408310631087a976a963a8a361703183a063a0a380a740a340a32060a8769883a680a670969084a064a361a3206320a08480647143804132404310))).map Grid.toRows)
private def box8291_9_gram5_run0 : Option (Grid 12) := box8291_9_gram5_run0Rows.map Grid.ofRows
private theorem box8291_9_gram5_run0_eq : (box8291_9_gram4_left.bind (run row8291Orientation.signs 32 0x431043b8b38783a6a37640767083a76376408310631087a976a963a8a361703183a063a0a380a740a340a32060a8769883a680a670969084a064a361a3206320a08480647143804132404310)) = box8291_9_gram5_run0 := by decide +kernel

private def box8291_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram5_run0.bind (run row8291Orientation.signs 6 0x431043b8b38783a6a3764076))).map Grid.toRows)
private def box8291_9_gram5_run32 : Option (Grid 12) := box8291_9_gram5_run32Rows.map Grid.ofRows
private theorem box8291_9_gram5_run32_eq : (box8291_9_gram5_run0.bind (run row8291Orientation.signs 6 0x431043b8b38783a6a3764076)) = box8291_9_gram5_run32 := by decide +kernel

private theorem box8291_9_gram5_run : box8291_9_gram4_left.bind (run row8291Orientation.signs 38 0x431043b8b38783a6a37640767083a76376408310631087a976a963a8a361703183a063a0a380a740a340a32060a8769883a680a670969084a064a361a3206320a08480647143804132404310) = box8291_9_gram5_run32 :=
  run_from_eq row8291Orientation.signs 32 6 0x431043b8b38783a6a37640767083a76376408310631087a976a963a8a361703183a063a0a380a740a340a32060a8769883a680a670969084a064a361a3206320a08480647143804132404310 box8291_9_gram5_run0_eq (box8291_9_gram5_run32_eq)

def box8291_9_gram5 : Tree 12 := .close 38 0x431043b8b38783a6a37640767083a76376408310631087a976a963a8a361703183a063a0a380a740a340a32060a8769883a680a670969084a064a361a3206320a08480647143804132404310
private theorem box8291_9_gram5_checked : box8291_9_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_9_gram5_run (by decide +kernel)

private def box8291_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram4_right.bind (run row8291Orientation.signs 32 0xb0a55074a06454a3ba83704353a250a2b342a0617460a360326076407540834053403240a1405320631063a8a09853b7b487b387b08783a68096a28690846084a364806454a250a2769087408340631060a8a098b09782968096a286a08690868294809490849064704390429261a3416341804121404310))).map Grid.toRows)
private def box8291_9_gram6_run0 : Option (Grid 12) := box8291_9_gram6_run0Rows.map Grid.ofRows
private theorem box8291_9_gram6_run0_eq : (box8291_9_gram4_right.bind (run row8291Orientation.signs 32 0xb0a55074a06454a3ba83704353a250a2b342a0617460a360326076407540834053403240a1405320631063a8a09853b7b487b387b08783a68096a28690846084a364806454a250a2769087408340631060a8a098b09782968096a286a08690868294809490849064704390429261a3416341804121404310)) = box8291_9_gram6_run0 := by decide +kernel

private def box8291_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram6_run0.bind (run row8291Orientation.signs 28 0xb0a55074a06454a3ba83704353a250a2b342a0617460a360326076407540834053403240a1405320631063a8a09853b7b487b387b08783a6))).map Grid.toRows)
private def box8291_9_gram6_run32 : Option (Grid 12) := box8291_9_gram6_run32Rows.map Grid.ofRows
private theorem box8291_9_gram6_run32_eq : (box8291_9_gram6_run0.bind (run row8291Orientation.signs 28 0xb0a55074a06454a3ba83704353a250a2b342a0617460a360326076407540834053403240a1405320631063a8a09853b7b487b387b08783a6)) = box8291_9_gram6_run32 := by decide +kernel

private theorem box8291_9_gram6_run : box8291_9_gram4_right.bind (run row8291Orientation.signs 60 0xb0a55074a06454a3ba83704353a250a2b342a0617460a360326076407540834053403240a1405320631063a8a09853b7b487b387b08783a68096a28690846084a364806454a250a2769087408340631060a8a098b09782968096a286a08690868294809490849064704390429261a3416341804121404310) = box8291_9_gram6_run32 :=
  run_from_eq row8291Orientation.signs 32 28 0xb0a55074a06454a3ba83704353a250a2b342a0617460a360326076407540834053403240a1405320631063a8a09853b7b487b387b08783a68096a28690846084a364806454a250a2769087408340631060a8a098b09782968096a286a08690868294809490849064704390429261a3416341804121404310 box8291_9_gram6_run0_eq (box8291_9_gram6_run32_eq)

def box8291_9_gram6 : Tree 12 := .close 60 0xb0a55074a06454a3ba83704353a250a2b342a0617460a360326076407540834053403240a1405320631063a8a09853b7b487b387b08783a68096a28690846084a364806454a250a2769087408340631060a8a098b09782968096a286a08690868294809490849064704390429261a3416341804121404310
private theorem box8291_9_gram6_checked : box8291_9_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box8291_9_gram6_run (by decide +kernel)

def box8291_9_gram4 : Tree 12 := .split 1 0x8062 0 4 (51898821410473) box8291_9_gram5 box8291_9_gram6
private theorem box8291_9_gram4_checked : box8291_9_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_9_gram4_run box8291_9_gram4_left_eq box8291_9_gram4_right_eq box8291_9_gram5_checked box8291_9_gram6_checked

def box8291_9_gram2 : Tree 12 := .split 3 0x904180413240 0 6 (69094882116933) box8291_9_gram3 box8291_9_gram4
private theorem box8291_9_gram2_checked : box8291_9_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_9_gram2_run box8291_9_gram2_left_eq box8291_9_gram2_right_eq box8291_9_gram3_checked box8291_9_gram4_checked

private def box8291_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram1_right.bind (run row8291Orientation.signs 32 0x8054859254928092509290529042504292619251214085a954a995a885b7829642a595a485a491a461a45074826454a251a295427542a1425142926187907290754021408096a28642a5829490847243704354a290423240431060a88296a28642a58294926180414031729021404310a28642a5829470439261403121404310a28642a590a482949261403121404310a2868294926140312140431040314310))).map Grid.toRows)
private def box8291_9_gram7_run0 : Option (Grid 12) := box8291_9_gram7_run0Rows.map Grid.ofRows
private theorem box8291_9_gram7_run0_eq : (box8291_9_gram1_right.bind (run row8291Orientation.signs 32 0x8054859254928092509290529042504292619251214085a954a995a885b7829642a595a485a491a461a45074826454a251a295427542a1425142926187907290754021408096a28642a5829490847243704354a290423240431060a88296a28642a58294926180414031729021404310a28642a5829470439261403121404310a28642a590a482949261403121404310a2868294926140312140431040314310)) = box8291_9_gram7_run0 := by decide +kernel

private def box8291_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram7_run0.bind (run row8291Orientation.signs 32 0x8054859254928092509290529042504292619251214085a954a995a885b7829642a595a485a491a461a45074826454a251a295427542a1425142926187907290754021408096a28642a5829490847243704354a290423240431060a88296a286))).map Grid.toRows)
private def box8291_9_gram7_run32 : Option (Grid 12) := box8291_9_gram7_run32Rows.map Grid.ofRows
private theorem box8291_9_gram7_run32_eq : (box8291_9_gram7_run0.bind (run row8291Orientation.signs 32 0x8054859254928092509290529042504292619251214085a954a995a885b7829642a595a485a491a461a45074826454a251a295427542a1425142926187907290754021408096a28642a5829490847243704354a290423240431060a88296a286)) = box8291_9_gram7_run32 := by decide +kernel

private def box8291_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram7_run32.bind (run row8291Orientation.signs 16 0x8054859254928092509290529042504292619251214085a954a995a885b78296))).map Grid.toRows)
private def box8291_9_gram7_run64 : Option (Grid 12) := box8291_9_gram7_run64Rows.map Grid.ofRows
private theorem box8291_9_gram7_run64_eq : (box8291_9_gram7_run32.bind (run row8291Orientation.signs 16 0x8054859254928092509290529042504292619251214085a954a995a885b78296)) = box8291_9_gram7_run64 := by decide +kernel

private theorem box8291_9_gram7_run : box8291_9_gram1_right.bind (run row8291Orientation.signs 80 0x8054859254928092509290529042504292619251214085a954a995a885b7829642a595a485a491a461a45074826454a251a295427542a1425142926187907290754021408096a28642a5829490847243704354a290423240431060a88296a28642a58294926180414031729021404310a28642a5829470439261403121404310a28642a590a482949261403121404310a2868294926140312140431040314310) = box8291_9_gram7_run64 :=
  run_from_eq row8291Orientation.signs 32 48 0x8054859254928092509290529042504292619251214085a954a995a885b7829642a595a485a491a461a45074826454a251a295427542a1425142926187907290754021408096a28642a5829490847243704354a290423240431060a88296a28642a58294926180414031729021404310a28642a5829470439261403121404310a28642a590a482949261403121404310a2868294926140312140431040314310 box8291_9_gram7_run0_eq (run_from_eq row8291Orientation.signs 32 16 0x8054859254928092509290529042504292619251214085a954a995a885b7829642a595a485a491a461a45074826454a251a295427542a1425142926187907290754021408096a28642a5829490847243704354a290423240431060a88296a286 box8291_9_gram7_run32_eq (box8291_9_gram7_run64_eq))

def box8291_9_gram7 : Tree 12 := .close 80 0x8054859254928092509290529042504292619251214085a954a995a885b7829642a595a485a491a461a45074826454a251a295427542a1425142926187907290754021408096a28642a5829490847243704354a290423240431060a88296a28642a58294926180414031729021404310a28642a5829470439261403121404310a28642a590a482949261403121404310a2868294926140312140431040314310
private theorem box8291_9_gram7_checked : box8291_9_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box8291_9_gram7_run (by decide +kernel)

def box8291_9_gram1 : Tree 12 := .split 0 0x0 0 4 (80480235959032) box8291_9_gram2 box8291_9_gram7
private theorem box8291_9_gram1_checked : box8291_9_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_9_gram1_run box8291_9_gram1_left_eq box8291_9_gram1_right_eq box8291_9_gram2_checked box8291_9_gram7_checked

private def box8291_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram0_right.bind (run row8291Orientation.signs 1 0x4061))).map Grid.toRows)
private def box8291_9_gram8_run0 : Option (Grid 12) := box8291_9_gram8_run0Rows.map Grid.ofRows
private theorem box8291_9_gram8_run0_eq : (box8291_9_gram0_right.bind (run row8291Orientation.signs 1 0x4061)) = box8291_9_gram8_run0 := by decide +kernel

private theorem box8291_9_gram8_run : box8291_9_gram0_right.bind (run row8291Orientation.signs 1 0x4061) = box8291_9_gram8_run0 :=
  box8291_9_gram8_run0_eq

private def box8291_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram8_run0 0 0 0 4 (76657241585670) false).map Grid.toRows)
private def box8291_9_gram8_left : Option (Grid 12) := box8291_9_gram8_leftRows.map Grid.ofRows
private theorem box8291_9_gram8_left_eq : splitChild? row8291Orientation.signs box8291_9_gram8_run0 0 0 0 4 (76657241585670) false = box8291_9_gram8_left := by decide +kernel

private def box8291_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram8_run0 0 0 0 4 (76657241585670) true).map Grid.toRows)
private def box8291_9_gram8_right : Option (Grid 12) := box8291_9_gram8_rightRows.map Grid.ofRows
private theorem box8291_9_gram8_right_eq : splitChild? row8291Orientation.signs box8291_9_gram8_run0 0 0 0 4 (76657241585670) true = box8291_9_gram8_right := by decide +kernel

private theorem box8291_9_gram9_run : box8291_9_gram8_left.bind (run row8291Orientation.signs 0 0x0) = box8291_9_gram8_left :=
  run_from_zero row8291Orientation.signs 0 box8291_9_gram8_left

private def box8291_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram8_left 0 0 0 6 (160649832626973) false).map Grid.toRows)
private def box8291_9_gram9_left : Option (Grid 12) := box8291_9_gram9_leftRows.map Grid.ofRows
private theorem box8291_9_gram9_left_eq : splitChild? row8291Orientation.signs box8291_9_gram8_left 0 0 0 6 (160649832626973) false = box8291_9_gram9_left := by decide +kernel

private def box8291_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram8_left 0 0 0 6 (160649832626973) true).map Grid.toRows)
private def box8291_9_gram9_right : Option (Grid 12) := box8291_9_gram9_rightRows.map Grid.ofRows
private theorem box8291_9_gram9_right_eq : splitChild? row8291Orientation.signs box8291_9_gram8_left 0 0 0 6 (160649832626973) true = box8291_9_gram9_right := by decide +kernel

private def box8291_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram9_left.bind (run row8291Orientation.signs 1 0x9062))).map Grid.toRows)
private def box8291_9_gram10_run0 : Option (Grid 12) := box8291_9_gram10_run0Rows.map Grid.ofRows
private theorem box8291_9_gram10_run0_eq : (box8291_9_gram9_left.bind (run row8291Orientation.signs 1 0x9062)) = box8291_9_gram10_run0 := by decide +kernel

private theorem box8291_9_gram10_run : box8291_9_gram9_left.bind (run row8291Orientation.signs 1 0x9062) = box8291_9_gram10_run0 :=
  box8291_9_gram10_run0_eq

private def box8291_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram10_run0 0 0 0 4 (49987324223792) false).map Grid.toRows)
private def box8291_9_gram10_left : Option (Grid 12) := box8291_9_gram10_leftRows.map Grid.ofRows
private theorem box8291_9_gram10_left_eq : splitChild? row8291Orientation.signs box8291_9_gram10_run0 0 0 0 4 (49987324223792) false = box8291_9_gram10_left := by decide +kernel

private def box8291_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram10_run0 0 0 0 4 (49987324223792) true).map Grid.toRows)
private def box8291_9_gram10_right : Option (Grid 12) := box8291_9_gram10_rightRows.map Grid.ofRows
private theorem box8291_9_gram10_right_eq : splitChild? row8291Orientation.signs box8291_9_gram10_run0 0 0 0 4 (49987324223792) true = box8291_9_gram10_right := by decide +kernel

private def box8291_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram10_left.bind (run row8291Orientation.signs 4 0x2130904132404310))).map Grid.toRows)
private def box8291_9_gram11_run0 : Option (Grid 12) := box8291_9_gram11_run0Rows.map Grid.ofRows
private theorem box8291_9_gram11_run0_eq : (box8291_9_gram10_left.bind (run row8291Orientation.signs 4 0x2130904132404310)) = box8291_9_gram11_run0 := by decide +kernel

private theorem box8291_9_gram11_run : box8291_9_gram10_left.bind (run row8291Orientation.signs 4 0x2130904132404310) = box8291_9_gram11_run0 :=
  box8291_9_gram11_run0_eq

private def box8291_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram11_run0 0 0 0 6 (137761094999463) false).map Grid.toRows)
private def box8291_9_gram11_left : Option (Grid 12) := box8291_9_gram11_leftRows.map Grid.ofRows
private theorem box8291_9_gram11_left_eq : splitChild? row8291Orientation.signs box8291_9_gram11_run0 0 0 0 6 (137761094999463) false = box8291_9_gram11_left := by decide +kernel

private def box8291_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram11_run0 0 0 0 6 (137761094999463) true).map Grid.toRows)
private def box8291_9_gram11_right : Option (Grid 12) := box8291_9_gram11_rightRows.map Grid.ofRows
private theorem box8291_9_gram11_right_eq : splitChild? row8291Orientation.signs box8291_9_gram11_run0 0 0 0 6 (137761094999463) true = box8291_9_gram11_right := by decide +kernel

private def box8291_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram11_left.bind (run row8291Orientation.signs 15 0xa28676a9769882969261a740874080a69286a0648240a09880a680949064))).map Grid.toRows)
private def box8291_9_gram12_run0 : Option (Grid 12) := box8291_9_gram12_run0Rows.map Grid.ofRows
private theorem box8291_9_gram12_run0_eq : (box8291_9_gram11_left.bind (run row8291Orientation.signs 15 0xa28676a9769882969261a740874080a69286a0648240a09880a680949064)) = box8291_9_gram12_run0 := by decide +kernel

private theorem box8291_9_gram12_run : box8291_9_gram11_left.bind (run row8291Orientation.signs 15 0xa28676a9769882969261a740874080a69286a0648240a09880a680949064) = box8291_9_gram12_run0 :=
  box8291_9_gram12_run0_eq

private def box8291_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram12_run0 0 0 0 4 (36652365542853) false).map Grid.toRows)
private def box8291_9_gram12_left : Option (Grid 12) := box8291_9_gram12_leftRows.map Grid.ofRows
private theorem box8291_9_gram12_left_eq : splitChild? row8291Orientation.signs box8291_9_gram12_run0 0 0 0 4 (36652365542853) false = box8291_9_gram12_left := by decide +kernel

private def box8291_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram12_run0 0 0 0 4 (36652365542853) true).map Grid.toRows)
private def box8291_9_gram12_right : Option (Grid 12) := box8291_9_gram12_rightRows.map Grid.ofRows
private theorem box8291_9_gram12_right_eq : splitChild? row8291Orientation.signs box8291_9_gram12_run0 0 0 0 4 (36652365542853) true = box8291_9_gram12_right := by decide +kernel

private def box8291_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram12_left.bind (run row8291Orientation.signs 32 0x82b7b287829672b5b2a57542926154a0ba80b2407230213087a9b08780a6a286a07682947064b07350a2b34276919261b480a74087408240724032402140723071302130b098b09780a67096a28690a4a06470434260824032404310))).map Grid.toRows)
private def box8291_9_gram13_run0 : Option (Grid 12) := box8291_9_gram13_run0Rows.map Grid.ofRows
private theorem box8291_9_gram13_run0_eq : (box8291_9_gram12_left.bind (run row8291Orientation.signs 32 0x82b7b287829672b5b2a57542926154a0ba80b2407230213087a9b08780a6a286a07682947064b07350a2b34276919261b480a74087408240724032402140723071302130b098b09780a67096a28690a4a06470434260824032404310)) = box8291_9_gram13_run0 := by decide +kernel

private def box8291_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram13_run0.bind (run row8291Orientation.signs 14 0x82b7b287829672b5b2a57542926154a0ba80b2407230213087a9b087))).map Grid.toRows)
private def box8291_9_gram13_run32 : Option (Grid 12) := box8291_9_gram13_run32Rows.map Grid.ofRows
private theorem box8291_9_gram13_run32_eq : (box8291_9_gram13_run0.bind (run row8291Orientation.signs 14 0x82b7b287829672b5b2a57542926154a0ba80b2407230213087a9b087)) = box8291_9_gram13_run32 := by decide +kernel

private theorem box8291_9_gram13_run : box8291_9_gram12_left.bind (run row8291Orientation.signs 46 0x82b7b287829672b5b2a57542926154a0ba80b2407230213087a9b08780a6a286a07682947064b07350a2b34276919261b480a74087408240724032402140723071302130b098b09780a67096a28690a4a06470434260824032404310) = box8291_9_gram13_run32 :=
  run_from_eq row8291Orientation.signs 32 14 0x82b7b287829672b5b2a57542926154a0ba80b2407230213087a9b08780a6a286a07682947064b07350a2b34276919261b480a74087408240724032402140723071302130b098b09780a67096a28690a4a06470434260824032404310 box8291_9_gram13_run0_eq (box8291_9_gram13_run32_eq)

def box8291_9_gram13 : Tree 12 := .close 46 0x82b7b287829672b5b2a57542926154a0ba80b2407230213087a9b08780a6a286a07682947064b07350a2b34276919261b480a74087408240724032402140723071302130b098b09780a67096a28690a4a06470434260824032404310
private theorem box8291_9_gram13_checked : box8291_9_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box8291_9_gram13_run (by decide +kernel)

private def box8291_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram12_right.bind (run row8291Orientation.signs 15 0x72a5a78075407240723054a8a2868294704350a29261a041804121404310))).map Grid.toRows)
private def box8291_9_gram14_run0 : Option (Grid 12) := box8291_9_gram14_run0Rows.map Grid.ofRows
private theorem box8291_9_gram14_run0_eq : (box8291_9_gram12_right.bind (run row8291Orientation.signs 15 0x72a5a78075407240723054a8a2868294704350a29261a041804121404310)) = box8291_9_gram14_run0 := by decide +kernel

private theorem box8291_9_gram14_run : box8291_9_gram12_right.bind (run row8291Orientation.signs 15 0x72a5a78075407240723054a8a2868294704350a29261a041804121404310) = box8291_9_gram14_run0 :=
  box8291_9_gram14_run0_eq

def box8291_9_gram14 : Tree 12 := .close 15 0x72a5a78075407240723054a8a2868294704350a29261a041804121404310
private theorem box8291_9_gram14_checked : box8291_9_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box8291_9_gram14_run (by decide +kernel)

def box8291_9_gram12 : Tree 12 := .split 15 0xa28676a9769882969261a740874080a69286a0648240a09880a680949064 0 4 (36652365542853) box8291_9_gram13 box8291_9_gram14
private theorem box8291_9_gram12_checked : box8291_9_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box8291_9_gram12_run box8291_9_gram12_left_eq box8291_9_gram12_right_eq box8291_9_gram13_checked box8291_9_gram14_checked

private def box8291_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram11_right.bind (run row8291Orientation.signs 17 0xa2868240806282408062824080628240806282969261926080a690a4a06490625062))).map Grid.toRows)
private def box8291_9_gram15_run0 : Option (Grid 12) := box8291_9_gram15_run0Rows.map Grid.ofRows
private theorem box8291_9_gram15_run0_eq : (box8291_9_gram11_right.bind (run row8291Orientation.signs 17 0xa2868240806282408062824080628240806282969261926080a690a4a06490625062)) = box8291_9_gram15_run0 := by decide +kernel

private theorem box8291_9_gram15_run : box8291_9_gram11_right.bind (run row8291Orientation.signs 17 0xa2868240806282408062824080628240806282969261926080a690a4a06490625062) = box8291_9_gram15_run0 :=
  box8291_9_gram15_run0_eq

private def box8291_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram15_run0 0 0 0 4 (36652365542853) false).map Grid.toRows)
private def box8291_9_gram15_left : Option (Grid 12) := box8291_9_gram15_leftRows.map Grid.ofRows
private theorem box8291_9_gram15_left_eq : splitChild? row8291Orientation.signs box8291_9_gram15_run0 0 0 0 4 (36652365542853) false = box8291_9_gram15_left := by decide +kernel

private def box8291_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram15_run0 0 0 0 4 (36652365542853) true).map Grid.toRows)
private def box8291_9_gram15_right : Option (Grid 12) := box8291_9_gram15_rightRows.map Grid.ofRows
private theorem box8291_9_gram15_right_eq : splitChild? row8291Orientation.signs box8291_9_gram15_run0 0 0 0 4 (36652365542853) true = box8291_9_gram15_right := by decide +kernel

private def box8291_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram15_left.bind (run row8291Orientation.signs 13 0xa286824042a5a28682407230a094908480647043806282404310))).map Grid.toRows)
private def box8291_9_gram16_run0 : Option (Grid 12) := box8291_9_gram16_run0Rows.map Grid.ofRows
private theorem box8291_9_gram16_run0_eq : (box8291_9_gram15_left.bind (run row8291Orientation.signs 13 0xa286824042a5a28682407230a094908480647043806282404310)) = box8291_9_gram16_run0 := by decide +kernel

private theorem box8291_9_gram16_run : box8291_9_gram15_left.bind (run row8291Orientation.signs 13 0xa286824042a5a28682407230a094908480647043806282404310) = box8291_9_gram16_run0 :=
  box8291_9_gram16_run0_eq

private def box8291_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram16_run0 0 0 0 6 (149205463813218) false).map Grid.toRows)
private def box8291_9_gram16_left : Option (Grid 12) := box8291_9_gram16_leftRows.map Grid.ofRows
private theorem box8291_9_gram16_left_eq : splitChild? row8291Orientation.signs box8291_9_gram16_run0 0 0 0 6 (149205463813218) false = box8291_9_gram16_left := by decide +kernel

private def box8291_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_9_gram16_run0 0 0 0 6 (149205463813218) true).map Grid.toRows)
private def box8291_9_gram16_right : Option (Grid 12) := box8291_9_gram16_rightRows.map Grid.ofRows
private theorem box8291_9_gram16_right_eq : splitChild? row8291Orientation.signs box8291_9_gram16_run0 0 0 0 6 (149205463813218) true = box8291_9_gram16_right := by decide +kernel

private def box8291_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram16_left.bind (run row8291Orientation.signs 22 0x54707450754075b850a885b750a2754285a054a087407540724080a67096a28690a48294a06454a250a24260))).map Grid.toRows)
private def box8291_9_gram17_run0 : Option (Grid 12) := box8291_9_gram17_run0Rows.map Grid.ofRows
private theorem box8291_9_gram17_run0_eq : (box8291_9_gram16_left.bind (run row8291Orientation.signs 22 0x54707450754075b850a885b750a2754285a054a087407540724080a67096a28690a48294a06454a250a24260)) = box8291_9_gram17_run0 := by decide +kernel

private theorem box8291_9_gram17_run : box8291_9_gram16_left.bind (run row8291Orientation.signs 22 0x54707450754075b850a885b750a2754285a054a087407540724080a67096a28690a48294a06454a250a24260) = box8291_9_gram17_run0 :=
  box8291_9_gram17_run0_eq

def box8291_9_gram17 : Tree 12 := .close 22 0x54707450754075b850a885b750a2754285a054a087407540724080a67096a28690a48294a06454a250a24260
private theorem box8291_9_gram17_checked : box8291_9_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box8291_9_gram17_run (by decide +kernel)

private def box8291_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram16_right.bind (run row8291Orientation.signs 32 0x54707450754075b854a885b785a6705454a250a25042653285a0754087a9a09853b78096a286829465a254a2a792b34263429042b4807540824072403240b0979286b2a542a5b96454a250a2b4805320b097a2869084b9648062b0525042824080a6a06450a26320))).map Grid.toRows)
private def box8291_9_gram18_run0 : Option (Grid 12) := box8291_9_gram18_run0Rows.map Grid.ofRows
private theorem box8291_9_gram18_run0_eq : (box8291_9_gram16_right.bind (run row8291Orientation.signs 32 0x54707450754075b854a885b785a6705454a250a25042653285a0754087a9a09853b78096a286829465a254a2a792b34263429042b4807540824072403240b0979286b2a542a5b96454a250a2b4805320b097a2869084b9648062b0525042824080a6a06450a26320)) = box8291_9_gram18_run0 := by decide +kernel

private def box8291_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram18_run0.bind (run row8291Orientation.signs 20 0x54707450754075b854a885b785a6705454a250a25042653285a0754087a9a09853b78096a2868294))).map Grid.toRows)
private def box8291_9_gram18_run32 : Option (Grid 12) := box8291_9_gram18_run32Rows.map Grid.ofRows
private theorem box8291_9_gram18_run32_eq : (box8291_9_gram18_run0.bind (run row8291Orientation.signs 20 0x54707450754075b854a885b785a6705454a250a25042653285a0754087a9a09853b78096a2868294)) = box8291_9_gram18_run32 := by decide +kernel

private theorem box8291_9_gram18_run : box8291_9_gram16_right.bind (run row8291Orientation.signs 52 0x54707450754075b854a885b785a6705454a250a25042653285a0754087a9a09853b78096a286829465a254a2a792b34263429042b4807540824072403240b0979286b2a542a5b96454a250a2b4805320b097a2869084b9648062b0525042824080a6a06450a26320) = box8291_9_gram18_run32 :=
  run_from_eq row8291Orientation.signs 32 20 0x54707450754075b854a885b785a6705454a250a25042653285a0754087a9a09853b78096a286829465a254a2a792b34263429042b4807540824072403240b0979286b2a542a5b96454a250a2b4805320b097a2869084b9648062b0525042824080a6a06450a26320 box8291_9_gram18_run0_eq (box8291_9_gram18_run32_eq)

def box8291_9_gram18 : Tree 12 := .close 52 0x54707450754075b854a885b785a6705454a250a25042653285a0754087a9a09853b78096a286829465a254a2a792b34263429042b4807540824072403240b0979286b2a542a5b96454a250a2b4805320b097a2869084b9648062b0525042824080a6a06450a26320
private theorem box8291_9_gram18_checked : box8291_9_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box8291_9_gram18_run (by decide +kernel)

def box8291_9_gram16 : Tree 12 := .split 13 0xa286824042a5a28682407230a094908480647043806282404310 0 6 (149205463813218) box8291_9_gram17 box8291_9_gram18
private theorem box8291_9_gram16_checked : box8291_9_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box8291_9_gram16_run box8291_9_gram16_left_eq box8291_9_gram16_right_eq box8291_9_gram17_checked box8291_9_gram18_checked

private def box8291_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram15_right.bind (run row8291Orientation.signs 32 0x95a35362a3529352934263423240652095a865a885b753b7b38783a6a286928642a595a4637453a2b342b4807540834053408240324087a976a953b7b097b987a28642a59084507454a250a2a7928062b052768087407540a34082407240723080a6a2868294a0945074a064b243704354a28062b34290429261a34163408240324021404310))).map Grid.toRows)
private def box8291_9_gram19_run0 : Option (Grid 12) := box8291_9_gram19_run0Rows.map Grid.ofRows
private theorem box8291_9_gram19_run0_eq : (box8291_9_gram15_right.bind (run row8291Orientation.signs 32 0x95a35362a3529352934263423240652095a865a885b753b7b38783a6a286928642a595a4637453a2b342b4807540834053408240324087a976a953b7b097b987a28642a59084507454a250a2a7928062b052768087407540a34082407240723080a6a2868294a0945074a064b243704354a28062b34290429261a34163408240324021404310)) = box8291_9_gram19_run0 := by decide +kernel

private def box8291_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram19_run0.bind (run row8291Orientation.signs 32 0x95a35362a3529352934263423240652095a865a885b753b7b38783a6a286928642a595a4637453a2b342b4807540834053408240324087a976a953b7b097b987a28642a59084))).map Grid.toRows)
private def box8291_9_gram19_run32 : Option (Grid 12) := box8291_9_gram19_run32Rows.map Grid.ofRows
private theorem box8291_9_gram19_run32_eq : (box8291_9_gram19_run0.bind (run row8291Orientation.signs 32 0x95a35362a3529352934263423240652095a865a885b753b7b38783a6a286928642a595a4637453a2b342b4807540834053408240324087a976a953b7b097b987a28642a59084)) = box8291_9_gram19_run32 := by decide +kernel

private def box8291_9_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram19_run32.bind (run row8291Orientation.signs 3 0x95a35362a352))).map Grid.toRows)
private def box8291_9_gram19_run64 : Option (Grid 12) := box8291_9_gram19_run64Rows.map Grid.ofRows
private theorem box8291_9_gram19_run64_eq : (box8291_9_gram19_run32.bind (run row8291Orientation.signs 3 0x95a35362a352)) = box8291_9_gram19_run64 := by decide +kernel

private theorem box8291_9_gram19_run : box8291_9_gram15_right.bind (run row8291Orientation.signs 67 0x95a35362a3529352934263423240652095a865a885b753b7b38783a6a286928642a595a4637453a2b342b4807540834053408240324087a976a953b7b097b987a28642a59084507454a250a2a7928062b052768087407540a34082407240723080a6a2868294a0945074a064b243704354a28062b34290429261a34163408240324021404310) = box8291_9_gram19_run64 :=
  run_from_eq row8291Orientation.signs 32 35 0x95a35362a3529352934263423240652095a865a885b753b7b38783a6a286928642a595a4637453a2b342b4807540834053408240324087a976a953b7b097b987a28642a59084507454a250a2a7928062b052768087407540a34082407240723080a6a2868294a0945074a064b243704354a28062b34290429261a34163408240324021404310 box8291_9_gram19_run0_eq (run_from_eq row8291Orientation.signs 32 3 0x95a35362a3529352934263423240652095a865a885b753b7b38783a6a286928642a595a4637453a2b342b4807540834053408240324087a976a953b7b097b987a28642a59084 box8291_9_gram19_run32_eq (box8291_9_gram19_run64_eq))

def box8291_9_gram19 : Tree 12 := .close 67 0x95a35362a3529352934263423240652095a865a885b753b7b38783a6a286928642a595a4637453a2b342b4807540834053408240324087a976a953b7b097b987a28642a59084507454a250a2a7928062b052768087407540a34082407240723080a6a2868294a0945074a064b243704354a28062b34290429261a34163408240324021404310
private theorem box8291_9_gram19_checked : box8291_9_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box8291_9_gram19_run (by decide +kernel)

def box8291_9_gram15 : Tree 12 := .split 17 0xa2868240806282408062824080628240806282969261926080a690a4a06490625062 0 4 (36652365542853) box8291_9_gram16 box8291_9_gram19
private theorem box8291_9_gram15_checked : box8291_9_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box8291_9_gram15_run box8291_9_gram15_left_eq box8291_9_gram15_right_eq box8291_9_gram16_checked box8291_9_gram19_checked

def box8291_9_gram11 : Tree 12 := .split 4 0x2130904132404310 0 6 (137761094999463) box8291_9_gram12 box8291_9_gram15
private theorem box8291_9_gram11_checked : box8291_9_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box8291_9_gram11_run box8291_9_gram11_left_eq box8291_9_gram11_right_eq box8291_9_gram12_checked box8291_9_gram15_checked

private def box8291_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram10_right.bind (run row8291Orientation.signs 32 0x6095908590a4507470435062a05260526532543285907540534074b895a865a885b7637453745074704365a254a263427540324087a976a974b853b7b38783a6a28642a595a482946374507454a250a2a792b34275407240324087a976a9a0988296a286b2a542a582945074b24354a250a2a79290429261a32183407240324021407698a28642a5806272308296a28682949084704392616341804121404310))).map Grid.toRows)
private def box8291_9_gram20_run0 : Option (Grid 12) := box8291_9_gram20_run0Rows.map Grid.ofRows
private theorem box8291_9_gram20_run0_eq : (box8291_9_gram10_right.bind (run row8291Orientation.signs 32 0x6095908590a4507470435062a05260526532543285907540534074b895a865a885b7637453745074704365a254a263427540324087a976a974b853b7b38783a6a28642a595a482946374507454a250a2a792b34275407240324087a976a9a0988296a286b2a542a582945074b24354a250a2a79290429261a32183407240324021407698a28642a5806272308296a28682949084704392616341804121404310)) = box8291_9_gram20_run0 := by decide +kernel

private def box8291_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram20_run0.bind (run row8291Orientation.signs 32 0x6095908590a4507470435062a05260526532543285907540534074b895a865a885b7637453745074704365a254a263427540324087a976a974b853b7b38783a6a28642a595a482946374507454a250a2a792b34275407240324087a976a9a098))).map Grid.toRows)
private def box8291_9_gram20_run32 : Option (Grid 12) := box8291_9_gram20_run32Rows.map Grid.ofRows
private theorem box8291_9_gram20_run32_eq : (box8291_9_gram20_run0.bind (run row8291Orientation.signs 32 0x6095908590a4507470435062a05260526532543285907540534074b895a865a885b7637453745074704365a254a263427540324087a976a974b853b7b38783a6a28642a595a482946374507454a250a2a792b34275407240324087a976a9a098)) = box8291_9_gram20_run32 := by decide +kernel

private def box8291_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram20_run32.bind (run row8291Orientation.signs 16 0x6095908590a4507470435062a05260526532543285907540534074b895a865a8))).map Grid.toRows)
private def box8291_9_gram20_run64 : Option (Grid 12) := box8291_9_gram20_run64Rows.map Grid.ofRows
private theorem box8291_9_gram20_run64_eq : (box8291_9_gram20_run32.bind (run row8291Orientation.signs 16 0x6095908590a4507470435062a05260526532543285907540534074b895a865a8)) = box8291_9_gram20_run64 := by decide +kernel

private theorem box8291_9_gram20_run : box8291_9_gram10_right.bind (run row8291Orientation.signs 80 0x6095908590a4507470435062a05260526532543285907540534074b895a865a885b7637453745074704365a254a263427540324087a976a974b853b7b38783a6a28642a595a482946374507454a250a2a792b34275407240324087a976a9a0988296a286b2a542a582945074b24354a250a2a79290429261a32183407240324021407698a28642a5806272308296a28682949084704392616341804121404310) = box8291_9_gram20_run64 :=
  run_from_eq row8291Orientation.signs 32 48 0x6095908590a4507470435062a05260526532543285907540534074b895a865a885b7637453745074704365a254a263427540324087a976a974b853b7b38783a6a28642a595a482946374507454a250a2a792b34275407240324087a976a9a0988296a286b2a542a582945074b24354a250a2a79290429261a32183407240324021407698a28642a5806272308296a28682949084704392616341804121404310 box8291_9_gram20_run0_eq (run_from_eq row8291Orientation.signs 32 16 0x6095908590a4507470435062a05260526532543285907540534074b895a865a885b7637453745074704365a254a263427540324087a976a974b853b7b38783a6a28642a595a482946374507454a250a2a792b34275407240324087a976a9a098 box8291_9_gram20_run32_eq (box8291_9_gram20_run64_eq))

def box8291_9_gram20 : Tree 12 := .close 80 0x6095908590a4507470435062a05260526532543285907540534074b895a865a885b7637453745074704365a254a263427540324087a976a974b853b7b38783a6a28642a595a482946374507454a250a2a792b34275407240324087a976a9a0988296a286b2a542a582945074b24354a250a2a79290429261a32183407240324021407698a28642a5806272308296a28682949084704392616341804121404310
private theorem box8291_9_gram20_checked : box8291_9_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box8291_9_gram20_run (by decide +kernel)

def box8291_9_gram10 : Tree 12 := .split 1 0x9062 0 4 (49987324223792) box8291_9_gram11 box8291_9_gram20
private theorem box8291_9_gram10_checked : box8291_9_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box8291_9_gram10_run box8291_9_gram10_left_eq box8291_9_gram10_right_eq box8291_9_gram11_checked box8291_9_gram20_checked

private def box8291_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram9_right.bind (run row8291Orientation.signs 32 0x85b085a0854050a4b073704354a250a280624062b052b342a042604250428240324043204310a286b2a542a550a48264705454a250a280624062a04260427540a28642a550a4829454a250a240628290a098a28642a582948094906260428290a286928642a5809490628290a28692868094906282909286908482a0a240a09880a640968094a0649062))).map Grid.toRows)
private def box8291_9_gram21_run0 : Option (Grid 12) := box8291_9_gram21_run0Rows.map Grid.ofRows
private theorem box8291_9_gram21_run0_eq : (box8291_9_gram9_right.bind (run row8291Orientation.signs 32 0x85b085a0854050a4b073704354a250a280624062b052b342a042604250428240324043204310a286b2a542a550a48264705454a250a280624062a04260427540a28642a550a4829454a250a240628290a098a28642a582948094906260428290a286928642a5809490628290a28692868094906282909286908482a0a240a09880a640968094a0649062)) = box8291_9_gram21_run0 := by decide +kernel

private def box8291_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram21_run0.bind (run row8291Orientation.signs 32 0x85b085a0854050a4b073704354a250a280624062b052b342a042604250428240324043204310a286b2a542a550a48264705454a250a280624062a04260427540a28642a550a4829454a2))).map Grid.toRows)
private def box8291_9_gram21_run32 : Option (Grid 12) := box8291_9_gram21_run32Rows.map Grid.ofRows
private theorem box8291_9_gram21_run32_eq : (box8291_9_gram21_run0.bind (run row8291Orientation.signs 32 0x85b085a0854050a4b073704354a250a280624062b052b342a042604250428240324043204310a286b2a542a550a48264705454a250a280624062a04260427540a28642a550a4829454a2)) = box8291_9_gram21_run32 := by decide +kernel

private def box8291_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram21_run32.bind (run row8291Orientation.signs 5 0x85b085a0854050a4b073))).map Grid.toRows)
private def box8291_9_gram21_run64 : Option (Grid 12) := box8291_9_gram21_run64Rows.map Grid.ofRows
private theorem box8291_9_gram21_run64_eq : (box8291_9_gram21_run32.bind (run row8291Orientation.signs 5 0x85b085a0854050a4b073)) = box8291_9_gram21_run64 := by decide +kernel

private theorem box8291_9_gram21_run : box8291_9_gram9_right.bind (run row8291Orientation.signs 69 0x85b085a0854050a4b073704354a250a280624062b052b342a042604250428240324043204310a286b2a542a550a48264705454a250a280624062a04260427540a28642a550a4829454a250a240628290a098a28642a582948094906260428290a286928642a5809490628290a28692868094906282909286908482a0a240a09880a640968094a0649062) = box8291_9_gram21_run64 :=
  run_from_eq row8291Orientation.signs 32 37 0x85b085a0854050a4b073704354a250a280624062b052b342a042604250428240324043204310a286b2a542a550a48264705454a250a280624062a04260427540a28642a550a4829454a250a240628290a098a28642a582948094906260428290a286928642a5809490628290a28692868094906282909286908482a0a240a09880a640968094a0649062 box8291_9_gram21_run0_eq (run_from_eq row8291Orientation.signs 32 5 0x85b085a0854050a4b073704354a250a280624062b052b342a042604250428240324043204310a286b2a542a550a48264705454a250a280624062a04260427540a28642a550a4829454a2 box8291_9_gram21_run32_eq (box8291_9_gram21_run64_eq))

def box8291_9_gram21 : Tree 12 := .close 69 0x85b085a0854050a4b073704354a250a280624062b052b342a042604250428240324043204310a286b2a542a550a48264705454a250a280624062a04260427540a28642a550a4829454a250a240628290a098a28642a582948094906260428290a286928642a5809490628290a28692868094906282909286908482a0a240a09880a640968094a0649062
private theorem box8291_9_gram21_checked : box8291_9_gram21.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box8291_9_gram21_run (by decide +kernel)

def box8291_9_gram9 : Tree 12 := .split 0 0x0 0 6 (160649832626973) box8291_9_gram10 box8291_9_gram21
private theorem box8291_9_gram9_checked : box8291_9_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box8291_9_gram9_run box8291_9_gram9_left_eq box8291_9_gram9_right_eq box8291_9_gram10_checked box8291_9_gram21_checked

private def box8291_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram8_right.bind (run row8291Orientation.signs 32 0x809550626591952195a885b795a491a451a27542a1425142879075402140a28642a582947243704354a28062604292614031729032402140a28642a582948296a28642a58294926121404310a28642a582949261403121404310a28642a582949261403121404310a286829490847043926140312140431080a690626042a04140314310))).map Grid.toRows)
private def box8291_9_gram22_run0 : Option (Grid 12) := box8291_9_gram22_run0Rows.map Grid.ofRows
private theorem box8291_9_gram22_run0_eq : (box8291_9_gram8_right.bind (run row8291Orientation.signs 32 0x809550626591952195a885b795a491a451a27542a1425142879075402140a28642a582947243704354a28062604292614031729032402140a28642a582948296a28642a58294926121404310a28642a582949261403121404310a28642a582949261403121404310a286829490847043926140312140431080a690626042a04140314310)) = box8291_9_gram22_run0 := by decide +kernel

private def box8291_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram22_run0.bind (run row8291Orientation.signs 32 0x809550626591952195a885b795a491a451a27542a1425142879075402140a28642a582947243704354a28062604292614031729032402140a28642a582948296a28642a5))).map Grid.toRows)
private def box8291_9_gram22_run32 : Option (Grid 12) := box8291_9_gram22_run32Rows.map Grid.ofRows
private theorem box8291_9_gram22_run32_eq : (box8291_9_gram22_run0.bind (run row8291Orientation.signs 32 0x809550626591952195a885b795a491a451a27542a1425142879075402140a28642a582947243704354a28062604292614031729032402140a28642a582948296a28642a5)) = box8291_9_gram22_run32 := by decide +kernel

private def box8291_9_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_9_gram22_run32.bind (run row8291Orientation.signs 2 0x80955062))).map Grid.toRows)
private def box8291_9_gram22_run64 : Option (Grid 12) := box8291_9_gram22_run64Rows.map Grid.ofRows
private theorem box8291_9_gram22_run64_eq : (box8291_9_gram22_run32.bind (run row8291Orientation.signs 2 0x80955062)) = box8291_9_gram22_run64 := by decide +kernel

private theorem box8291_9_gram22_run : box8291_9_gram8_right.bind (run row8291Orientation.signs 66 0x809550626591952195a885b795a491a451a27542a1425142879075402140a28642a582947243704354a28062604292614031729032402140a28642a582948296a28642a58294926121404310a28642a582949261403121404310a28642a582949261403121404310a286829490847043926140312140431080a690626042a04140314310) = box8291_9_gram22_run64 :=
  run_from_eq row8291Orientation.signs 32 34 0x809550626591952195a885b795a491a451a27542a1425142879075402140a28642a582947243704354a28062604292614031729032402140a28642a582948296a28642a58294926121404310a28642a582949261403121404310a28642a582949261403121404310a286829490847043926140312140431080a690626042a04140314310 box8291_9_gram22_run0_eq (run_from_eq row8291Orientation.signs 32 2 0x809550626591952195a885b795a491a451a27542a1425142879075402140a28642a582947243704354a28062604292614031729032402140a28642a582948296a28642a5 box8291_9_gram22_run32_eq (box8291_9_gram22_run64_eq))

def box8291_9_gram22 : Tree 12 := .close 66 0x809550626591952195a885b795a491a451a27542a1425142879075402140a28642a582947243704354a28062604292614031729032402140a28642a582948296a28642a58294926121404310a28642a582949261403121404310a28642a582949261403121404310a286829490847043926140312140431080a690626042a04140314310
private theorem box8291_9_gram22_checked : box8291_9_gram22.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box8291_9_gram22_run (by decide +kernel)

def box8291_9_gram8 : Tree 12 := .split 1 0x4061 0 4 (76657241585670) box8291_9_gram9 box8291_9_gram22
private theorem box8291_9_gram8_checked : box8291_9_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_9_gram8_run box8291_9_gram8_left_eq box8291_9_gram8_right_eq box8291_9_gram9_checked box8291_9_gram22_checked

def box8291_9_gram0 : Tree 12 := .split 19 0x703140212140321087a9b4a892a682a6a28675b451a4a864b254714343718341a04140212140 0 6 (114872357371953) box8291_9_gram1 box8291_9_gram8
private theorem box8291_9_gram0_checked : box8291_9_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_9_start = true :=
  Tree.checkToFrom_split_eq box8291_9_gram0_run box8291_9_gram0_left_eq box8291_9_gram0_right_eq box8291_9_gram1_checked box8291_9_gram8_checked

def box8291_9 : CoherenceTree 12 := .box box8291_9_gram0

theorem box8291_9_checked : box8291_9.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box8291_9_gram0)
    box8291_9_start_eq box8291_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

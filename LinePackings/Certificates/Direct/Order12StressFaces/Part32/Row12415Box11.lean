module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12415_11_start : Option (Grid 12) := box12415_11_startRows.map Grid.ofRows
private theorem box12415_11_start_eq : (some (angleStart row12415Pattern row12415Cuts (207851678114774, 208221114021707))) = box12415_11_start := by decide +kernel

private def box12415_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_start.bind (run row12415Orientation.signs 8 0x2130a27661a48143a372637243813270))).map Grid.toRows)
private def box12415_11_gram0_run0 : Option (Grid 12) := box12415_11_gram0_run0Rows.map Grid.ofRows
private theorem box12415_11_gram0_run0_eq : (box12415_11_start.bind (run row12415Orientation.signs 8 0x2130a27661a48143a372637243813270)) = box12415_11_gram0_run0 := by decide +kernel

private theorem box12415_11_gram0_run : box12415_11_start.bind (run row12415Orientation.signs 8 0x2130a27661a48143a372637243813270) = box12415_11_gram0_run0 :=
  box12415_11_gram0_run0_eq

private def box12415_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram0_run0 0 0 3 5 (-113787393433199) false).map Grid.toRows)
private def box12415_11_gram0_left : Option (Grid 12) := box12415_11_gram0_leftRows.map Grid.ofRows
private theorem box12415_11_gram0_left_eq : splitChild? row12415Orientation.signs box12415_11_gram0_run0 0 0 3 5 (-113787393433199) false = box12415_11_gram0_left := by decide +kernel

private def box12415_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram0_run0 0 0 3 5 (-113787393433199) true).map Grid.toRows)
private def box12415_11_gram0_right : Option (Grid 12) := box12415_11_gram0_rightRows.map Grid.ofRows
private theorem box12415_11_gram0_right_eq : splitChild? row12415Orientation.signs box12415_11_gram0_run0 0 0 3 5 (-113787393433199) true = box12415_11_gram0_right := by decide +kernel

private def box12415_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram0_left.bind (run row12415Orientation.signs 19 0xa573a543a3212130321053a7a375a573a543a241a3212130321053a7a37521a4a2544253a543))).map Grid.toRows)
private def box12415_11_gram1_run0 : Option (Grid 12) := box12415_11_gram1_run0Rows.map Grid.ofRows
private theorem box12415_11_gram1_run0_eq : (box12415_11_gram0_left.bind (run row12415Orientation.signs 19 0xa573a543a3212130321053a7a375a573a543a241a3212130321053a7a37521a4a2544253a543)) = box12415_11_gram1_run0 := by decide +kernel

private theorem box12415_11_gram1_run : box12415_11_gram0_left.bind (run row12415Orientation.signs 19 0xa573a543a3212130321053a7a375a573a543a241a3212130321053a7a37521a4a2544253a543) = box12415_11_gram1_run0 :=
  box12415_11_gram1_run0_eq

def box12415_11_gram1 : Tree 12 := .close 19 0xa573a543a3212130321053a7a375a573a543a241a3212130321053a7a37521a4a2544253a543
private theorem box12415_11_gram1_checked : box12415_11_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box12415_11_gram1_run (by decide +kernel)

private def box12415_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram0_right.bind (run row12415Orientation.signs 30 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9))).map Grid.toRows)
private def box12415_11_gram2_run0 : Option (Grid 12) := box12415_11_gram2_run0Rows.map Grid.ofRows
private theorem box12415_11_gram2_run0_eq : (box12415_11_gram0_right.bind (run row12415Orientation.signs 30 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9)) = box12415_11_gram2_run0 := by decide +kernel

private theorem box12415_11_gram2_run : box12415_11_gram0_right.bind (run row12415Orientation.signs 30 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9) = box12415_11_gram2_run0 :=
  box12415_11_gram2_run0_eq

private def box12415_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram2_run0 0 0 1 5 (115688162351394) false).map Grid.toRows)
private def box12415_11_gram2_left : Option (Grid 12) := box12415_11_gram2_leftRows.map Grid.ofRows
private theorem box12415_11_gram2_left_eq : splitChild? row12415Orientation.signs box12415_11_gram2_run0 0 0 1 5 (115688162351394) false = box12415_11_gram2_left := by decide +kernel

private def box12415_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram2_run0 0 0 1 5 (115688162351394) true).map Grid.toRows)
private def box12415_11_gram2_right : Option (Grid 12) := box12415_11_gram2_rightRows.map Grid.ofRows
private theorem box12415_11_gram2_right_eq : splitChild? row12415Orientation.signs box12415_11_gram2_run0 0 0 1 5 (115688162351394) true = box12415_11_gram2_right := by decide +kernel

private def box12415_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram2_left.bind (run row12415Orientation.signs 7 0x96bab4a998b4ba94b4a9ba94ba64))).map Grid.toRows)
private def box12415_11_gram3_run0 : Option (Grid 12) := box12415_11_gram3_run0Rows.map Grid.ofRows
private theorem box12415_11_gram3_run0_eq : (box12415_11_gram2_left.bind (run row12415Orientation.signs 7 0x96bab4a998b4ba94b4a9ba94ba64)) = box12415_11_gram3_run0 := by decide +kernel

private theorem box12415_11_gram3_run : box12415_11_gram2_left.bind (run row12415Orientation.signs 7 0x96bab4a998b4ba94b4a9ba94ba64) = box12415_11_gram3_run0 :=
  box12415_11_gram3_run0_eq

private def box12415_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram3_run0 0 0 3 5 (-69641681919149) false).map Grid.toRows)
private def box12415_11_gram3_left : Option (Grid 12) := box12415_11_gram3_leftRows.map Grid.ofRows
private theorem box12415_11_gram3_left_eq : splitChild? row12415Orientation.signs box12415_11_gram3_run0 0 0 3 5 (-69641681919149) false = box12415_11_gram3_left := by decide +kernel

private def box12415_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram3_run0 0 0 3 5 (-69641681919149) true).map Grid.toRows)
private def box12415_11_gram3_right : Option (Grid 12) := box12415_11_gram3_rightRows.map Grid.ofRows
private theorem box12415_11_gram3_right_eq : splitChild? row12415Orientation.signs box12415_11_gram3_run0 0 0 3 5 (-69641681919149) true = box12415_11_gram3_right := by decide +kernel

private def box12415_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram3_left.bind (run row12415Orientation.signs 2 0x87534253))).map Grid.toRows)
private def box12415_11_gram4_run0 : Option (Grid 12) := box12415_11_gram4_run0Rows.map Grid.ofRows
private theorem box12415_11_gram4_run0_eq : (box12415_11_gram3_left.bind (run row12415Orientation.signs 2 0x87534253)) = box12415_11_gram4_run0 := by decide +kernel

private theorem box12415_11_gram4_run : box12415_11_gram3_left.bind (run row12415Orientation.signs 2 0x87534253) = box12415_11_gram4_run0 :=
  box12415_11_gram4_run0_eq

private def box12415_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram4_run0 0 0 1 5 (72656125637078) false).map Grid.toRows)
private def box12415_11_gram4_left : Option (Grid 12) := box12415_11_gram4_leftRows.map Grid.ofRows
private theorem box12415_11_gram4_left_eq : splitChild? row12415Orientation.signs box12415_11_gram4_run0 0 0 1 5 (72656125637078) false = box12415_11_gram4_left := by decide +kernel

private def box12415_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram4_run0 0 0 1 5 (72656125637078) true).map Grid.toRows)
private def box12415_11_gram4_right : Option (Grid 12) := box12415_11_gram4_rightRows.map Grid.ofRows
private theorem box12415_11_gram4_right_eq : splitChild? row12415Orientation.signs box12415_11_gram4_run0 0 0 1 5 (72656125637078) true = box12415_11_gram4_right := by decide +kernel

private def box12415_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram4_left.bind (run row12415Orientation.signs 32 0x62b1b26121306120321021bab1a861a8b198a2b6b286816598b486b498a4ba94b194ba84814365a1615021304310a8b9b4a9ba846051405150415031403132404310a8b984b965a961a853a782a542a5a875987598b486b495a4b184a3514051a5415031403184b943a8a875987595a491a451a4a15491546154a571a541))).map Grid.toRows)
private def box12415_11_gram5_run0 : Option (Grid 12) := box12415_11_gram5_run0Rows.map Grid.ofRows
private theorem box12415_11_gram5_run0_eq : (box12415_11_gram4_left.bind (run row12415Orientation.signs 32 0x62b1b26121306120321021bab1a861a8b198a2b6b286816598b486b498a4ba94b194ba84814365a1615021304310a8b9b4a9ba846051405150415031403132404310a8b984b965a961a853a782a542a5a875987598b486b495a4b184a3514051a5415031403184b943a8a875987595a491a451a4a15491546154a571a541)) = box12415_11_gram5_run0 := by decide +kernel

private def box12415_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram5_run0.bind (run row12415Orientation.signs 31 0x62b1b26121306120321021bab1a861a8b198a2b6b286816598b486b498a4ba94b194ba84814365a1615021304310a8b9b4a9ba8460514051504150314031))).map Grid.toRows)
private def box12415_11_gram5_run32 : Option (Grid 12) := box12415_11_gram5_run32Rows.map Grid.ofRows
private theorem box12415_11_gram5_run32_eq : (box12415_11_gram5_run0.bind (run row12415Orientation.signs 31 0x62b1b26121306120321021bab1a861a8b198a2b6b286816598b486b498a4ba94b194ba84814365a1615021304310a8b9b4a9ba8460514051504150314031)) = box12415_11_gram5_run32 := by decide +kernel

private theorem box12415_11_gram5_run : box12415_11_gram4_left.bind (run row12415Orientation.signs 63 0x62b1b26121306120321021bab1a861a8b198a2b6b286816598b486b498a4ba94b194ba84814365a1615021304310a8b9b4a9ba846051405150415031403132404310a8b984b965a961a853a782a542a5a875987598b486b495a4b184a3514051a5415031403184b943a8a875987595a491a451a4a15491546154a571a541) = box12415_11_gram5_run32 :=
  run_from_eq row12415Orientation.signs 32 31 0x62b1b26121306120321021bab1a861a8b198a2b6b286816598b486b498a4ba94b194ba84814365a1615021304310a8b9b4a9ba846051405150415031403132404310a8b984b965a961a853a782a542a5a875987598b486b495a4b184a3514051a5415031403184b943a8a875987595a491a451a4a15491546154a571a541 box12415_11_gram5_run0_eq (box12415_11_gram5_run32_eq)

def box12415_11_gram5 : Tree 12 := .close 63 0x62b1b26121306120321021bab1a861a8b198a2b6b286816598b486b498a4ba94b194ba84814365a1615021304310a8b9b4a9ba846051405150415031403132404310a8b984b965a961a853a782a542a5a875987598b486b495a4b184a3514051a5415031403184b943a8a875987595a491a451a4a15491546154a571a541
private theorem box12415_11_gram5_checked : box12415_11_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box12415_11_gram5_run (by decide +kernel)

private def box12415_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram4_right.bind (run row12415Orientation.signs 5 0x21303210213032102153))).map Grid.toRows)
private def box12415_11_gram6_run0 : Option (Grid 12) := box12415_11_gram6_run0Rows.map Grid.ofRows
private theorem box12415_11_gram6_run0_eq : (box12415_11_gram4_right.bind (run row12415Orientation.signs 5 0x21303210213032102153)) = box12415_11_gram6_run0 := by decide +kernel

private theorem box12415_11_gram6_run : box12415_11_gram4_right.bind (run row12415Orientation.signs 5 0x21303210213032102153) = box12415_11_gram6_run0 :=
  box12415_11_gram6_run0_eq

private def box12415_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram6_run0 0 0 3 5 (-91714537676174) false).map Grid.toRows)
private def box12415_11_gram6_left : Option (Grid 12) := box12415_11_gram6_leftRows.map Grid.ofRows
private theorem box12415_11_gram6_left_eq : splitChild? row12415Orientation.signs box12415_11_gram6_run0 0 0 3 5 (-91714537676174) false = box12415_11_gram6_left := by decide +kernel

private def box12415_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram6_run0 0 0 3 5 (-91714537676174) true).map Grid.toRows)
private def box12415_11_gram6_right : Option (Grid 12) := box12415_11_gram6_rightRows.map Grid.ofRows
private theorem box12415_11_gram6_right_eq : splitChild? row12415Orientation.signs box12415_11_gram6_run0 0 0 3 5 (-91714537676174) true = box12415_11_gram6_right := by decide +kernel

private def box12415_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram6_left.bind (run row12415Orientation.signs 32 0x964164b9b4a996b8987598b486b495a4ba848673a543637291726172713276a1a871a571a861a32181702130321092a67285847586b463b4b3847483827381436172743271325132703276a1a271a261425196414321213061203210728584756084748382737453825374327132513242514031432121303210728586b4915482738253827142512130321086b984b9a8759875875342532153a543))).map Grid.toRows)
private def box12415_11_gram7_run0 : Option (Grid 12) := box12415_11_gram7_run0Rows.map Grid.ofRows
private theorem box12415_11_gram7_run0_eq : (box12415_11_gram6_left.bind (run row12415Orientation.signs 32 0x964164b9b4a996b8987598b486b495a4ba848673a543637291726172713276a1a871a571a861a32181702130321092a67285847586b463b4b3847483827381436172743271325132703276a1a271a261425196414321213061203210728584756084748382737453825374327132513242514031432121303210728586b4915482738253827142512130321086b984b9a8759875875342532153a543)) = box12415_11_gram7_run0 := by decide +kernel

private def box12415_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram7_run0.bind (run row12415Orientation.signs 32 0x964164b9b4a996b8987598b486b495a4ba848673a543637291726172713276a1a871a571a861a32181702130321092a67285847586b463b4b3847483827381436172743271325132703276a1a271a261425196414321213061203210))).map Grid.toRows)
private def box12415_11_gram7_run32 : Option (Grid 12) := box12415_11_gram7_run32Rows.map Grid.ofRows
private theorem box12415_11_gram7_run32_eq : (box12415_11_gram7_run0.bind (run row12415Orientation.signs 32 0x964164b9b4a996b8987598b486b495a4ba848673a543637291726172713276a1a871a571a861a32181702130321092a67285847586b463b4b3847483827381436172743271325132703276a1a271a261425196414321213061203210)) = box12415_11_gram7_run32 := by decide +kernel

private def box12415_11_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram7_run32.bind (run row12415Orientation.signs 14 0x964164b9b4a996b8987598b486b495a4ba848673a543637291726172))).map Grid.toRows)
private def box12415_11_gram7_run64 : Option (Grid 12) := box12415_11_gram7_run64Rows.map Grid.ofRows
private theorem box12415_11_gram7_run64_eq : (box12415_11_gram7_run32.bind (run row12415Orientation.signs 14 0x964164b9b4a996b8987598b486b495a4ba848673a543637291726172)) = box12415_11_gram7_run64 := by decide +kernel

private theorem box12415_11_gram7_run : box12415_11_gram6_left.bind (run row12415Orientation.signs 78 0x964164b9b4a996b8987598b486b495a4ba848673a543637291726172713276a1a871a571a861a32181702130321092a67285847586b463b4b3847483827381436172743271325132703276a1a271a261425196414321213061203210728584756084748382737453825374327132513242514031432121303210728586b4915482738253827142512130321086b984b9a8759875875342532153a543) = box12415_11_gram7_run64 :=
  run_from_eq row12415Orientation.signs 32 46 0x964164b9b4a996b8987598b486b495a4ba848673a543637291726172713276a1a871a571a861a32181702130321092a67285847586b463b4b3847483827381436172743271325132703276a1a271a261425196414321213061203210728584756084748382737453825374327132513242514031432121303210728586b4915482738253827142512130321086b984b9a8759875875342532153a543 box12415_11_gram7_run0_eq (run_from_eq row12415Orientation.signs 32 14 0x964164b9b4a996b8987598b486b495a4ba848673a543637291726172713276a1a871a571a861a32181702130321092a67285847586b463b4b3847483827381436172743271325132703276a1a271a261425196414321213061203210 box12415_11_gram7_run32_eq (box12415_11_gram7_run64_eq))

def box12415_11_gram7 : Tree 12 := .close 78 0x964164b9b4a996b8987598b486b495a4ba848673a543637291726172713276a1a871a571a861a32181702130321092a67285847586b463b4b3847483827381436172743271325132703276a1a271a261425196414321213061203210728584756084748382737453825374327132513242514031432121303210728586b4915482738253827142512130321086b984b9a8759875875342532153a543
private theorem box12415_11_gram7_checked : box12415_11_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box12415_11_gram7_run (by decide +kernel)

private theorem box12415_11_gram8_run : box12415_11_gram6_right.bind (run row12415Orientation.signs 0 0x0) = box12415_11_gram6_right :=
  run_from_zero row12415Orientation.signs 0 box12415_11_gram6_right

private def box12415_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram6_right 0 0 1 5 (94172143994236) false).map Grid.toRows)
private def box12415_11_gram8_left : Option (Grid 12) := box12415_11_gram8_leftRows.map Grid.ofRows
private theorem box12415_11_gram8_left_eq : splitChild? row12415Orientation.signs box12415_11_gram6_right 0 0 1 5 (94172143994236) false = box12415_11_gram8_left := by decide +kernel

private def box12415_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram6_right 0 0 1 5 (94172143994236) true).map Grid.toRows)
private def box12415_11_gram8_right : Option (Grid 12) := box12415_11_gram8_rightRows.map Grid.ofRows
private theorem box12415_11_gram8_right_eq : splitChild? row12415Orientation.signs box12415_11_gram6_right 0 0 1 5 (94172143994236) true = box12415_11_gram8_right := by decide +kernel

private def box12415_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram8_left.bind (run row12415Orientation.signs 14 0xa5414031431086b9987595a4a154a5719154715342514051a5415031))).map Grid.toRows)
private def box12415_11_gram9_run0 : Option (Grid 12) := box12415_11_gram9_run0Rows.map Grid.ofRows
private theorem box12415_11_gram9_run0_eq : (box12415_11_gram8_left.bind (run row12415Orientation.signs 14 0xa5414031431086b9987595a4a154a5719154715342514051a5415031)) = box12415_11_gram9_run0 := by decide +kernel

private theorem box12415_11_gram9_run : box12415_11_gram8_left.bind (run row12415Orientation.signs 14 0xa5414031431086b9987595a4a154a5719154715342514051a5415031) = box12415_11_gram9_run0 :=
  box12415_11_gram9_run0_eq

private def box12415_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram9_run0 0 0 3 5 (-80678109797662) false).map Grid.toRows)
private def box12415_11_gram9_left : Option (Grid 12) := box12415_11_gram9_leftRows.map Grid.ofRows
private theorem box12415_11_gram9_left_eq : splitChild? row12415Orientation.signs box12415_11_gram9_run0 0 0 3 5 (-80678109797662) false = box12415_11_gram9_left := by decide +kernel

private def box12415_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram9_run0 0 0 3 5 (-80678109797662) true).map Grid.toRows)
private def box12415_11_gram9_right : Option (Grid 12) := box12415_11_gram9_rightRows.map Grid.ofRows
private theorem box12415_11_gram9_right_eq : splitChild? row12415Orientation.signs box12415_11_gram9_run0 0 0 3 5 (-80678109797662) true = box12415_11_gram9_right := by decide +kernel

private def box12415_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram9_left.bind (run row12415Orientation.signs 32 0xa2b8b2a8a2b682b6b2a6b286a875a8b486b4ba94ba84a271a5412130a8b984b9b4a97285a875987598b495a4ba84a1548253a571321084b9a875987595a4718381538143a57182712130431032108175875371532153))).map Grid.toRows)
private def box12415_11_gram10_run0 : Option (Grid 12) := box12415_11_gram10_run0Rows.map Grid.ofRows
private theorem box12415_11_gram10_run0_eq : (box12415_11_gram9_left.bind (run row12415Orientation.signs 32 0xa2b8b2a8a2b682b6b2a6b286a875a8b486b4ba94ba84a271a5412130a8b984b9b4a97285a875987598b495a4ba84a1548253a571321084b9a875987595a4718381538143a57182712130431032108175875371532153)) = box12415_11_gram10_run0 := by decide +kernel

private def box12415_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram10_run0.bind (run row12415Orientation.signs 11 0xa2b8b2a8a2b682b6b2a6b286a875a8b486b4ba94ba84))).map Grid.toRows)
private def box12415_11_gram10_run32 : Option (Grid 12) := box12415_11_gram10_run32Rows.map Grid.ofRows
private theorem box12415_11_gram10_run32_eq : (box12415_11_gram10_run0.bind (run row12415Orientation.signs 11 0xa2b8b2a8a2b682b6b2a6b286a875a8b486b4ba94ba84)) = box12415_11_gram10_run32 := by decide +kernel

private theorem box12415_11_gram10_run : box12415_11_gram9_left.bind (run row12415Orientation.signs 43 0xa2b8b2a8a2b682b6b2a6b286a875a8b486b4ba94ba84a271a5412130a8b984b9b4a97285a875987598b495a4ba84a1548253a571321084b9a875987595a4718381538143a57182712130431032108175875371532153) = box12415_11_gram10_run32 :=
  run_from_eq row12415Orientation.signs 32 11 0xa2b8b2a8a2b682b6b2a6b286a875a8b486b4ba94ba84a271a5412130a8b984b9b4a97285a875987598b495a4ba84a1548253a571321084b9a875987595a4718381538143a57182712130431032108175875371532153 box12415_11_gram10_run0_eq (box12415_11_gram10_run32_eq)

def box12415_11_gram10 : Tree 12 := .close 43 0xa2b8b2a8a2b682b6b2a6b286a875a8b486b4ba94ba84a271a5412130a8b984b9b4a97285a875987598b495a4ba84a1548253a571321084b9a875987595a4718381538143a57182712130431032108175875371532153
private theorem box12415_11_gram10_checked : box12415_11_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box12415_11_gram10_run (by decide +kernel)

private def box12415_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram9_right.bind (run row12415Orientation.signs 32 0xb084b06460a2a2712130321084b9b4a964a821a7a2b6a0867285a8759875a8b486b495a4ba94ba84b08460848253b2434251a051a5413240213084b9b4a9b398a8759875937598b486b495a4ba84a1544253a871a57182719351a541a041803140313240213084b9a875987595a493a491a4b384a154718381538143a57143514031324043108175875371534051503140314310))).map Grid.toRows)
private def box12415_11_gram11_run0 : Option (Grid 12) := box12415_11_gram11_run0Rows.map Grid.ofRows
private theorem box12415_11_gram11_run0_eq : (box12415_11_gram9_right.bind (run row12415Orientation.signs 32 0xb084b06460a2a2712130321084b9b4a964a821a7a2b6a0867285a8759875a8b486b495a4ba94ba84b08460848253b2434251a051a5413240213084b9b4a9b398a8759875937598b486b495a4ba84a1544253a871a57182719351a541a041803140313240213084b9a875987595a493a491a4b384a154718381538143a57143514031324043108175875371534051503140314310)) = box12415_11_gram11_run0 := by decide +kernel

private def box12415_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram11_run0.bind (run row12415Orientation.signs 32 0xb084b06460a2a2712130321084b9b4a964a821a7a2b6a0867285a8759875a8b486b495a4ba94ba84b08460848253b2434251a051a5413240213084b9b4a9b398a8759875937598b486b495a4ba84a1544253a871))).map Grid.toRows)
private def box12415_11_gram11_run32 : Option (Grid 12) := box12415_11_gram11_run32Rows.map Grid.ofRows
private theorem box12415_11_gram11_run32_eq : (box12415_11_gram11_run0.bind (run row12415Orientation.signs 32 0xb084b06460a2a2712130321084b9b4a964a821a7a2b6a0867285a8759875a8b486b495a4ba94ba84b08460848253b2434251a051a5413240213084b9b4a9b398a8759875937598b486b495a4ba84a1544253a871)) = box12415_11_gram11_run32 := by decide +kernel

private def box12415_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram11_run32.bind (run row12415Orientation.signs 10 0xb084b06460a2a2712130321084b9b4a964a821a7))).map Grid.toRows)
private def box12415_11_gram11_run64 : Option (Grid 12) := box12415_11_gram11_run64Rows.map Grid.ofRows
private theorem box12415_11_gram11_run64_eq : (box12415_11_gram11_run32.bind (run row12415Orientation.signs 10 0xb084b06460a2a2712130321084b9b4a964a821a7)) = box12415_11_gram11_run64 := by decide +kernel

private theorem box12415_11_gram11_run : box12415_11_gram9_right.bind (run row12415Orientation.signs 74 0xb084b06460a2a2712130321084b9b4a964a821a7a2b6a0867285a8759875a8b486b495a4ba94ba84b08460848253b2434251a051a5413240213084b9b4a9b398a8759875937598b486b495a4ba84a1544253a871a57182719351a541a041803140313240213084b9a875987595a493a491a4b384a154718381538143a57143514031324043108175875371534051503140314310) = box12415_11_gram11_run64 :=
  run_from_eq row12415Orientation.signs 32 42 0xb084b06460a2a2712130321084b9b4a964a821a7a2b6a0867285a8759875a8b486b495a4ba94ba84b08460848253b2434251a051a5413240213084b9b4a9b398a8759875937598b486b495a4ba84a1544253a871a57182719351a541a041803140313240213084b9a875987595a493a491a4b384a154718381538143a57143514031324043108175875371534051503140314310 box12415_11_gram11_run0_eq (run_from_eq row12415Orientation.signs 32 10 0xb084b06460a2a2712130321084b9b4a964a821a7a2b6a0867285a8759875a8b486b495a4ba94ba84b08460848253b2434251a051a5413240213084b9b4a9b398a8759875937598b486b495a4ba84a1544253a871 box12415_11_gram11_run32_eq (box12415_11_gram11_run64_eq))

def box12415_11_gram11 : Tree 12 := .close 74 0xb084b06460a2a2712130321084b9b4a964a821a7a2b6a0867285a8759875a8b486b495a4ba94ba84b08460848253b2434251a051a5413240213084b9b4a9b398a8759875937598b486b495a4ba84a1544253a871a57182719351a541a041803140313240213084b9a875987595a493a491a4b384a154718381538143a57143514031324043108175875371534051503140314310
private theorem box12415_11_gram11_checked : box12415_11_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box12415_11_gram11_run (by decide +kernel)

def box12415_11_gram9 : Tree 12 := .split 14 0xa5414031431086b9987595a4a154a5719154715342514051a5415031 3 5 (-80678109797662) box12415_11_gram10 box12415_11_gram11
private theorem box12415_11_gram9_checked : box12415_11_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box12415_11_gram9_run box12415_11_gram9_left_eq box12415_11_gram9_right_eq box12415_11_gram10_checked box12415_11_gram11_checked

private def box12415_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram8_right.bind (run row12415Orientation.signs 32 0x6372917276a192b6634271329641432121306120321021303210917242512130321092b6728560848253b2432130321086b4864342516521632121306120321063b4b3848243743260514031432150212130321061522130321065a92153a57142515031))).map Grid.toRows)
private def box12415_11_gram12_run0 : Option (Grid 12) := box12415_11_gram12_run0Rows.map Grid.ofRows
private theorem box12415_11_gram12_run0_eq : (box12415_11_gram8_right.bind (run row12415Orientation.signs 32 0x6372917276a192b6634271329641432121306120321021303210917242512130321092b6728560848253b2432130321086b4864342516521632121306120321063b4b3848243743260514031432150212130321061522130321065a92153a57142515031)) = box12415_11_gram12_run0 := by decide +kernel

private def box12415_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram12_run0.bind (run row12415Orientation.signs 18 0x6372917276a192b6634271329641432121306120321021303210917242512130321092b6))).map Grid.toRows)
private def box12415_11_gram12_run32 : Option (Grid 12) := box12415_11_gram12_run32Rows.map Grid.ofRows
private theorem box12415_11_gram12_run32_eq : (box12415_11_gram12_run0.bind (run row12415Orientation.signs 18 0x6372917276a192b6634271329641432121306120321021303210917242512130321092b6)) = box12415_11_gram12_run32 := by decide +kernel

private theorem box12415_11_gram12_run : box12415_11_gram8_right.bind (run row12415Orientation.signs 50 0x6372917276a192b6634271329641432121306120321021303210917242512130321092b6728560848253b2432130321086b4864342516521632121306120321063b4b3848243743260514031432150212130321061522130321065a92153a57142515031) = box12415_11_gram12_run32 :=
  run_from_eq row12415Orientation.signs 32 18 0x6372917276a192b6634271329641432121306120321021303210917242512130321092b6728560848253b2432130321086b4864342516521632121306120321063b4b3848243743260514031432150212130321061522130321065a92153a57142515031 box12415_11_gram12_run0_eq (box12415_11_gram12_run32_eq)

private def box12415_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram12_run32 0 0 3 5 (-80678109797662) false).map Grid.toRows)
private def box12415_11_gram12_left : Option (Grid 12) := box12415_11_gram12_leftRows.map Grid.ofRows
private theorem box12415_11_gram12_left_eq : splitChild? row12415Orientation.signs box12415_11_gram12_run32 0 0 3 5 (-80678109797662) false = box12415_11_gram12_left := by decide +kernel

private def box12415_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram12_run32 0 0 3 5 (-80678109797662) true).map Grid.toRows)
private def box12415_11_gram12_right : Option (Grid 12) := box12415_11_gram12_rightRows.map Grid.ofRows
private theorem box12415_11_gram12_right_eq : splitChild? row12415Orientation.signs box12415_11_gram12_run32 0 0 3 5 (-80678109797662) true = box12415_11_gram12_right := by decide +kernel

private def box12415_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram12_left.bind (run row12415Orientation.signs 14 0x215442636372634276a1425143212130612032107285875382532153))).map Grid.toRows)
private def box12415_11_gram13_run0 : Option (Grid 12) := box12415_11_gram13_run0Rows.map Grid.ofRows
private theorem box12415_11_gram13_run0_eq : (box12415_11_gram12_left.bind (run row12415Orientation.signs 14 0x215442636372634276a1425143212130612032107285875382532153)) = box12415_11_gram13_run0 := by decide +kernel

private theorem box12415_11_gram13_run : box12415_11_gram12_left.bind (run row12415Orientation.signs 14 0x215442636372634276a1425143212130612032107285875382532153) = box12415_11_gram13_run0 :=
  box12415_11_gram13_run0_eq

def box12415_11_gram13 : Tree 12 := .close 14 0x215442636372634276a1425143212130612032107285875382532153
private theorem box12415_11_gram13_checked : box12415_11_gram13.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box12415_11_gram13_run (by decide +kernel)

private def box12415_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram12_right.bind (run row12415Orientation.signs 32 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194ba846154a873a573a37291726532a561a261a3216321b4a992b6ba94a194ba846154a873a37291726532a2619651a3216321b4a992b695a4a194ba846154a873a573a37291726532a861a561a2619651a321632192b6816595a4a1946154a873a573a37291726532a561a2619651a321632192b6a194615491726532a2619651632192b6a1946154917265329651632192b6615491726532965192b6615463729172653276a1965192b686b46372917271329641728584756154745382536532))).map Grid.toRows)
private def box12415_11_gram14_run0 : Option (Grid 12) := box12415_11_gram14_run0Rows.map Grid.ofRows
private theorem box12415_11_gram14_run0_eq : (box12415_11_gram12_right.bind (run row12415Orientation.signs 32 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194ba846154a873a573a37291726532a561a261a3216321b4a992b6ba94a194ba846154a873a37291726532a2619651a3216321b4a992b695a4a194ba846154a873a573a37291726532a861a561a2619651a321632192b6816595a4a1946154a873a573a37291726532a561a2619651a321632192b6a194615491726532a2619651632192b6a1946154917265329651632192b6615491726532965192b6615463729172653276a1965192b686b46372917271329641728584756154745382536532)) = box12415_11_gram14_run0 := by decide +kernel

private def box12415_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram14_run0.bind (run row12415Orientation.signs 32 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194ba846154a873a573a37291726532a561a261a3216321b4a992b6ba94a194ba846154a873a37291726532a2619651a3216321b4a992b695a4a194ba846154a873a573a37291726532a861a561a2619651a321632192b6816595a4a1946154a873a573a37291726532a561a2619651a321632192b6a194615491726532a2619651))).map Grid.toRows)
private def box12415_11_gram14_run32 : Option (Grid 12) := box12415_11_gram14_run32Rows.map Grid.ofRows
private theorem box12415_11_gram14_run32_eq : (box12415_11_gram14_run0.bind (run row12415Orientation.signs 32 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194ba846154a873a573a37291726532a561a261a3216321b4a992b6ba94a194ba846154a873a37291726532a2619651a3216321b4a992b695a4a194ba846154a873a573a37291726532a861a561a2619651a321632192b6816595a4a1946154a873a573a37291726532a561a2619651a321632192b6a194615491726532a2619651)) = box12415_11_gram14_run32 := by decide +kernel

private def box12415_11_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram14_run32.bind (run row12415Orientation.signs 32 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194ba846154a873a573a37291726532a561a261a3216321b4a992b6ba94a194ba846154a873a37291726532a2619651a3216321b4a992b695a4a194ba846154a873))).map Grid.toRows)
private def box12415_11_gram14_run64 : Option (Grid 12) := box12415_11_gram14_run64Rows.map Grid.ofRows
private theorem box12415_11_gram14_run64_eq : (box12415_11_gram14_run32.bind (run row12415Orientation.signs 32 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194ba846154a873a573a37291726532a561a261a3216321b4a992b6ba94a194ba846154a873a37291726532a2619651a3216321b4a992b695a4a194ba846154a873)) = box12415_11_gram14_run64 := by decide +kernel

private def box12415_11_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram14_run64.bind (run row12415Orientation.signs 32 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194))).map Grid.toRows)
private def box12415_11_gram14_run96 : Option (Grid 12) := box12415_11_gram14_run96Rows.map Grid.ofRows
private theorem box12415_11_gram14_run96_eq : (box12415_11_gram14_run64.bind (run row12415Orientation.signs 32 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194)) = box12415_11_gram14_run96 := by decide +kernel

private def box12415_11_gram14_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram14_run96.bind (run row12415Orientation.signs 3 0xb4a942b6ba94))).map Grid.toRows)
private def box12415_11_gram14_run128 : Option (Grid 12) := box12415_11_gram14_run128Rows.map Grid.ofRows
private theorem box12415_11_gram14_run128_eq : (box12415_11_gram14_run96.bind (run row12415Orientation.signs 3 0xb4a942b6ba94)) = box12415_11_gram14_run128 := by decide +kernel

private theorem box12415_11_gram14_run : box12415_11_gram12_right.bind (run row12415Orientation.signs 131 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194ba846154a873a573a37291726532a561a261a3216321b4a992b6ba94a194ba846154a873a37291726532a2619651a3216321b4a992b695a4a194ba846154a873a573a37291726532a861a561a2619651a321632192b6816595a4a1946154a873a573a37291726532a561a2619651a321632192b6a194615491726532a2619651632192b6a1946154917265329651632192b6615491726532965192b6615463729172653276a1965192b686b46372917271329641728584756154745382536532) = box12415_11_gram14_run128 :=
  run_from_eq row12415Orientation.signs 32 99 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194ba846154a873a573a37291726532a561a261a3216321b4a992b6ba94a194ba846154a873a37291726532a2619651a3216321b4a992b695a4a194ba846154a873a573a37291726532a861a561a2619651a321632192b6816595a4a1946154a873a573a37291726532a561a2619651a321632192b6a194615491726532a2619651632192b6a1946154917265329651632192b6615491726532965192b6615463729172653276a1965192b686b46372917271329641728584756154745382536532 box12415_11_gram14_run0_eq (run_from_eq row12415Orientation.signs 32 67 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194ba846154a873a573a37291726532a561a261a3216321b4a992b6ba94a194ba846154a873a37291726532a2619651a3216321b4a992b695a4a194ba846154a873a573a37291726532a861a561a2619651a321632192b6816595a4a1946154a873a573a37291726532a561a2619651a321632192b6a194615491726532a2619651 box12415_11_gram14_run32_eq (run_from_eq row12415Orientation.signs 32 35 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194ba846154a873a573a37291726532a561a261a3216321b4a992b6ba94a194ba846154a873a37291726532a2619651a3216321b4a992b695a4a194ba846154a873 box12415_11_gram14_run64_eq (run_from_eq row12415Orientation.signs 32 3 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194 box12415_11_gram14_run96_eq (box12415_11_gram14_run128_eq))))

private def box12415_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram14_run128 0 0 1 5 (104930153172815) false).map Grid.toRows)
private def box12415_11_gram14_left : Option (Grid 12) := box12415_11_gram14_leftRows.map Grid.ofRows
private theorem box12415_11_gram14_left_eq : splitChild? row12415Orientation.signs box12415_11_gram14_run128 0 0 1 5 (104930153172815) false = box12415_11_gram14_left := by decide +kernel

private def box12415_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram14_run128 0 0 1 5 (104930153172815) true).map Grid.toRows)
private def box12415_11_gram14_right : Option (Grid 12) := box12415_11_gram14_rightRows.map Grid.ofRows
private theorem box12415_11_gram14_right_eq : splitChild? row12415Orientation.signs box12415_11_gram14_run128 0 0 1 5 (104930153172815) true = box12415_11_gram14_right := by decide +kernel

private def box12415_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram14_left.bind (run row12415Orientation.signs 28 0xa3626342a271a261425121306120321042b67285a1546154215482537153a543a37263726532643276a1a261435142516321213061203210))).map Grid.toRows)
private def box12415_11_gram15_run0 : Option (Grid 12) := box12415_11_gram15_run0Rows.map Grid.ofRows
private theorem box12415_11_gram15_run0_eq : (box12415_11_gram14_left.bind (run row12415Orientation.signs 28 0xa3626342a271a261425121306120321042b67285a1546154215482537153a543a37263726532643276a1a261435142516321213061203210)) = box12415_11_gram15_run0 := by decide +kernel

private theorem box12415_11_gram15_run : box12415_11_gram14_left.bind (run row12415Orientation.signs 28 0xa3626342a271a261425121306120321042b67285a1546154215482537153a543a37263726532643276a1a261435142516321213061203210) = box12415_11_gram15_run0 :=
  box12415_11_gram15_run0_eq

def box12415_11_gram15 : Tree 12 := .close 28 0xa3626342a271a261425121306120321042b67285a1546154215482537153a543a37263726532643276a1a261435142516321213061203210
private theorem box12415_11_gram15_checked : box12415_11_gram15.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box12415_11_gram15_run (by decide +kernel)

private def box12415_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram14_right.bind (run row12415Orientation.signs 8 0x20644062604264324251605140515031))).map Grid.toRows)
private def box12415_11_gram16_run0 : Option (Grid 12) := box12415_11_gram16_run0Rows.map Grid.ofRows
private theorem box12415_11_gram16_run0_eq : (box12415_11_gram14_right.bind (run row12415Orientation.signs 8 0x20644062604264324251605140515031)) = box12415_11_gram16_run0 := by decide +kernel

private theorem box12415_11_gram16_run : box12415_11_gram14_right.bind (run row12415Orientation.signs 8 0x20644062604264324251605140515031) = box12415_11_gram16_run0 :=
  box12415_11_gram16_run0_eq

def box12415_11_gram16 : Tree 12 := .close 8 0x20644062604264324251605140515031
private theorem box12415_11_gram16_checked : box12415_11_gram16.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box12415_11_gram16_run (by decide +kernel)

def box12415_11_gram14 : Tree 12 := .split 131 0xb4a942b6ba94a194ba8461542154a873a37291726532a261a3216321b4a992b642b68475ba94ba846154a8737453a3726532a2619651a32163214321b4a942b695a4ba94a194ba846154a873a573a37291726532a561a261a3216321b4a992b6ba94a194ba846154a873a37291726532a2619651a3216321b4a992b695a4a194ba846154a873a573a37291726532a861a561a2619651a321632192b6816595a4a1946154a873a573a37291726532a561a2619651a321632192b6a194615491726532a2619651632192b6a1946154917265329651632192b6615491726532965192b6615463729172653276a1965192b686b46372917271329641728584756154745382536532 1 5 (104930153172815) box12415_11_gram15 box12415_11_gram16
private theorem box12415_11_gram14_checked : box12415_11_gram14.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box12415_11_gram14_run box12415_11_gram14_left_eq box12415_11_gram14_right_eq box12415_11_gram15_checked box12415_11_gram16_checked

def box12415_11_gram12 : Tree 12 := .split 50 0x6372917276a192b6634271329641432121306120321021303210917242512130321092b6728560848253b2432130321086b4864342516521632121306120321063b4b3848243743260514031432150212130321061522130321065a92153a57142515031 3 5 (-80678109797662) box12415_11_gram13 box12415_11_gram14
private theorem box12415_11_gram12_checked : box12415_11_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box12415_11_gram12_run box12415_11_gram12_left_eq box12415_11_gram12_right_eq box12415_11_gram13_checked box12415_11_gram14_checked

def box12415_11_gram8 : Tree 12 := .split 0 0x0 1 5 (94172143994236) box12415_11_gram9 box12415_11_gram12
private theorem box12415_11_gram8_checked : box12415_11_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box12415_11_gram8_run box12415_11_gram8_left_eq box12415_11_gram8_right_eq box12415_11_gram9_checked box12415_11_gram12_checked

def box12415_11_gram6 : Tree 12 := .split 5 0x21303210213032102153 3 5 (-91714537676174) box12415_11_gram7 box12415_11_gram8
private theorem box12415_11_gram6_checked : box12415_11_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box12415_11_gram6_run box12415_11_gram6_left_eq box12415_11_gram6_right_eq box12415_11_gram7_checked box12415_11_gram8_checked

def box12415_11_gram4 : Tree 12 := .split 2 0x87534253 1 5 (72656125637078) box12415_11_gram5 box12415_11_gram6
private theorem box12415_11_gram4_checked : box12415_11_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box12415_11_gram4_run box12415_11_gram4_left_eq box12415_11_gram4_right_eq box12415_11_gram5_checked box12415_11_gram6_checked

private def box12415_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram3_right.bind (run row12415Orientation.signs 4 0x5387875353878753))).map Grid.toRows)
private def box12415_11_gram17_run0 : Option (Grid 12) := box12415_11_gram17_run0Rows.map Grid.ofRows
private theorem box12415_11_gram17_run0_eq : (box12415_11_gram3_right.bind (run row12415Orientation.signs 4 0x5387875353878753)) = box12415_11_gram17_run0 := by decide +kernel

private theorem box12415_11_gram17_run : box12415_11_gram3_right.bind (run row12415Orientation.signs 4 0x5387875353878753) = box12415_11_gram17_run0 :=
  box12415_11_gram17_run0_eq

def box12415_11_gram17 : Tree 12 := .close 4 0x5387875353878753
private theorem box12415_11_gram17_checked : box12415_11_gram17.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box12415_11_gram17_run (by decide +kernel)

def box12415_11_gram3 : Tree 12 := .split 7 0x96bab4a998b4ba94b4a9ba94ba64 3 5 (-69641681919149) box12415_11_gram4 box12415_11_gram17
private theorem box12415_11_gram3_checked : box12415_11_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box12415_11_gram3_run box12415_11_gram3_left_eq box12415_11_gram3_right_eq box12415_11_gram4_checked box12415_11_gram17_checked

private theorem box12415_11_gram18_run : box12415_11_gram2_right.bind (run row12415Orientation.signs 0 0x0) = box12415_11_gram2_right :=
  run_from_zero row12415Orientation.signs 0 box12415_11_gram2_right

private def box12415_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram2_right 0 0 3 5 (-69641681919149) false).map Grid.toRows)
private def box12415_11_gram18_left : Option (Grid 12) := box12415_11_gram18_leftRows.map Grid.ofRows
private theorem box12415_11_gram18_left_eq : splitChild? row12415Orientation.signs box12415_11_gram2_right 0 0 3 5 (-69641681919149) false = box12415_11_gram18_left := by decide +kernel

private def box12415_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_11_gram2_right 0 0 3 5 (-69641681919149) true).map Grid.toRows)
private def box12415_11_gram18_right : Option (Grid 12) := box12415_11_gram18_rightRows.map Grid.ofRows
private theorem box12415_11_gram18_right_eq : splitChild? row12415Orientation.signs box12415_11_gram2_right 0 0 3 5 (-69641681919149) true = box12415_11_gram18_right := by decide +kernel

private def box12415_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram18_left.bind (run row12415Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12415_11_gram19_run0 : Option (Grid 12) := box12415_11_gram19_run0Rows.map Grid.ofRows
private theorem box12415_11_gram19_run0_eq : (box12415_11_gram18_left.bind (run row12415Orientation.signs 2 0x31202153)) = box12415_11_gram19_run0 := by decide +kernel

private theorem box12415_11_gram19_run : box12415_11_gram18_left.bind (run row12415Orientation.signs 2 0x31202153) = box12415_11_gram19_run0 :=
  box12415_11_gram19_run0_eq

def box12415_11_gram19 : Tree 12 := .close 2 0x31202153
private theorem box12415_11_gram19_checked : box12415_11_gram19.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box12415_11_gram19_run (by decide +kernel)

private def box12415_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_11_gram18_right.bind (run row12415Orientation.signs 4 0x5387875353878753))).map Grid.toRows)
private def box12415_11_gram20_run0 : Option (Grid 12) := box12415_11_gram20_run0Rows.map Grid.ofRows
private theorem box12415_11_gram20_run0_eq : (box12415_11_gram18_right.bind (run row12415Orientation.signs 4 0x5387875353878753)) = box12415_11_gram20_run0 := by decide +kernel

private theorem box12415_11_gram20_run : box12415_11_gram18_right.bind (run row12415Orientation.signs 4 0x5387875353878753) = box12415_11_gram20_run0 :=
  box12415_11_gram20_run0_eq

def box12415_11_gram20 : Tree 12 := .close 4 0x5387875353878753
private theorem box12415_11_gram20_checked : box12415_11_gram20.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box12415_11_gram20_run (by decide +kernel)

def box12415_11_gram18 : Tree 12 := .split 0 0x0 3 5 (-69641681919149) box12415_11_gram19 box12415_11_gram20
private theorem box12415_11_gram18_checked : box12415_11_gram18.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12415_11_gram18_run box12415_11_gram18_left_eq box12415_11_gram18_right_eq box12415_11_gram19_checked box12415_11_gram20_checked

def box12415_11_gram2 : Tree 12 := .split 30 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64b4a9 1 5 (115688162351394) box12415_11_gram3 box12415_11_gram18
private theorem box12415_11_gram2_checked : box12415_11_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12415_11_gram2_run box12415_11_gram2_left_eq box12415_11_gram2_right_eq box12415_11_gram3_checked box12415_11_gram18_checked

def box12415_11_gram0 : Tree 12 := .split 8 0x2130a27661a48143a372637243813270 3 5 (-113787393433199) box12415_11_gram1 box12415_11_gram2
private theorem box12415_11_gram0_checked : box12415_11_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_11_start = true :=
  Tree.checkToFrom_split_eq box12415_11_gram0_run box12415_11_gram0_left_eq box12415_11_gram0_right_eq box12415_11_gram1_checked box12415_11_gram2_checked

def box12415_11 : CoherenceTree 12 := .box box12415_11_gram0

theorem box12415_11_checked : box12415_11.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12415_11_gram0)
    box12415_11_start_eq box12415_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

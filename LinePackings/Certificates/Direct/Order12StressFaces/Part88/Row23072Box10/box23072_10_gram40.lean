module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box10.Bounds

/-! # Gram checks for row 23072 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram0_right.bind (run row23072Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210))).map Grid.toRows)
private def box23072_10_gram40_run0 : Option (Grid 12) := box23072_10_gram40_run0Rows.map Grid.ofRows
private theorem box23072_10_gram40_run0_eq : (box23072_10_gram0_right.bind (run row23072Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210)) = box23072_10_gram40_run0 := by decide +kernel

private theorem box23072_10_gram40_run : box23072_10_gram0_right.bind (run row23072Orientation.signs 17 0x50212130321021532130321021532130321021532130321021533210215321303210) = box23072_10_gram40_run0 :=
  box23072_10_gram40_run0_eq

private def box23072_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram40_run0 0 0 1 11 (160244914980893) false).map Grid.toRows)
private def box23072_10_gram40_left : Option (Grid 12) := box23072_10_gram40_leftRows.map Grid.ofRows
private theorem box23072_10_gram40_left_eq : splitChild? row23072Orientation.signs box23072_10_gram40_run0 0 0 1 11 (160244914980893) false = box23072_10_gram40_left := by decide +kernel

private def box23072_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram40_run0 0 0 1 11 (160244914980893) true).map Grid.toRows)
private def box23072_10_gram40_right : Option (Grid 12) := box23072_10_gram40_rightRows.map Grid.ofRows
private theorem box23072_10_gram40_right_eq : splitChild? row23072Orientation.signs box23072_10_gram40_run0 0 0 1 11 (160244914980893) true = box23072_10_gram40_right := by decide +kernel

private def box23072_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram40_left.bind (run row23072Orientation.signs 3 0x54b1b460b051))).map Grid.toRows)
private def box23072_10_gram41_run0 : Option (Grid 12) := box23072_10_gram41_run0Rows.map Grid.ofRows
private theorem box23072_10_gram41_run0_eq : (box23072_10_gram40_left.bind (run row23072Orientation.signs 3 0x54b1b460b051)) = box23072_10_gram41_run0 := by decide +kernel

private theorem box23072_10_gram41_run : box23072_10_gram40_left.bind (run row23072Orientation.signs 3 0x54b1b460b051) = box23072_10_gram41_run0 :=
  box23072_10_gram41_run0_eq

private def box23072_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram41_run0 0 0 0 5 (164877039078830) false).map Grid.toRows)
private def box23072_10_gram41_left : Option (Grid 12) := box23072_10_gram41_leftRows.map Grid.ofRows
private theorem box23072_10_gram41_left_eq : splitChild? row23072Orientation.signs box23072_10_gram41_run0 0 0 0 5 (164877039078830) false = box23072_10_gram41_left := by decide +kernel

private def box23072_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram41_run0 0 0 0 5 (164877039078830) true).map Grid.toRows)
private def box23072_10_gram41_right : Option (Grid 12) := box23072_10_gram41_rightRows.map Grid.ofRows
private theorem box23072_10_gram41_right_eq : splitChild? row23072Orientation.signs box23072_10_gram41_run0 0 0 0 5 (164877039078830) true = box23072_10_gram41_right := by decide +kernel

private def box23072_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram41_left.bind (run row23072Orientation.signs 32 0x762161b07640213071206120321074ba71baa18721b5a16471537053b152b052b73275327132a861b7617461b261b0614061b351b25161b0b4906490b960b1602150213053206120531032107385a1647153215376a260527132b0614061b051502161b064902150213053207120321061b5738565b26052b251b0515021215065405310))).map Grid.toRows)
private def box23072_10_gram42_run0 : Option (Grid 12) := box23072_10_gram42_run0Rows.map Grid.ofRows
private theorem box23072_10_gram42_run0_eq : (box23072_10_gram41_left.bind (run row23072Orientation.signs 32 0x762161b07640213071206120321074ba71baa18721b5a16471537053b152b052b73275327132a861b7617461b261b0614061b351b25161b0b4906490b960b1602150213053206120531032107385a1647153215376a260527132b0614061b051502161b064902150213053207120321061b5738565b26052b251b0515021215065405310)) = box23072_10_gram42_run0 := by decide +kernel

private def box23072_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram42_run0.bind (run row23072Orientation.signs 32 0x762161b07640213071206120321074ba71baa18721b5a16471537053b152b052b73275327132a861b7617461b261b0614061b351b25161b0b4906490b960b16021502130))).map Grid.toRows)
private def box23072_10_gram42_run32 : Option (Grid 12) := box23072_10_gram42_run32Rows.map Grid.ofRows
private theorem box23072_10_gram42_run32_eq : (box23072_10_gram42_run0.bind (run row23072Orientation.signs 32 0x762161b07640213071206120321074ba71baa18721b5a16471537053b152b052b73275327132a861b7617461b261b0614061b351b25161b0b4906490b960b16021502130)) = box23072_10_gram42_run32 := by decide +kernel

private def box23072_10_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram42_run32.bind (run row23072Orientation.signs 2 0x762161b0))).map Grid.toRows)
private def box23072_10_gram42_run64 : Option (Grid 12) := box23072_10_gram42_run64Rows.map Grid.ofRows
private theorem box23072_10_gram42_run64_eq : (box23072_10_gram42_run32.bind (run row23072Orientation.signs 2 0x762161b0)) = box23072_10_gram42_run64 := by decide +kernel

private theorem box23072_10_gram42_run : box23072_10_gram41_left.bind (run row23072Orientation.signs 66 0x762161b07640213071206120321074ba71baa18721b5a16471537053b152b052b73275327132a861b7617461b261b0614061b351b25161b0b4906490b960b1602150213053206120531032107385a1647153215376a260527132b0614061b051502161b064902150213053207120321061b5738565b26052b251b0515021215065405310) = box23072_10_gram42_run64 :=
  run_from_eq row23072Orientation.signs 32 34 0x762161b07640213071206120321074ba71baa18721b5a16471537053b152b052b73275327132a861b7617461b261b0614061b351b25161b0b4906490b960b1602150213053206120531032107385a1647153215376a260527132b0614061b051502161b064902150213053207120321061b5738565b26052b251b0515021215065405310 box23072_10_gram42_run0_eq (run_from_eq row23072Orientation.signs 32 2 0x762161b07640213071206120321074ba71baa18721b5a16471537053b152b052b73275327132a861b7617461b261b0614061b351b25161b0b4906490b960b16021502130 box23072_10_gram42_run32_eq (box23072_10_gram42_run64_eq))

def box23072_10_gram42 : Tree 12 := .close 66 0x762161b07640213071206120321074ba71baa18721b5a16471537053b152b052b73275327132a861b7617461b261b0614061b351b25161b0b4906490b960b1602150213053206120531032107385a1647153215376a260527132b0614061b051502161b064902150213053207120321061b5738565b26052b251b0515021215065405310
private theorem box23072_10_gram42_checked : box23072_10_gram42.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram42_run (by decide +kernel)

private theorem box23072_10_gram43_run : box23072_10_gram41_right.bind (run row23072Orientation.signs 0 0x0) = box23072_10_gram41_right :=
  run_from_zero row23072Orientation.signs 0 box23072_10_gram41_right

private def box23072_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram41_right 0 0 1 11 (137605048961452) false).map Grid.toRows)
private def box23072_10_gram43_left : Option (Grid 12) := box23072_10_gram43_leftRows.map Grid.ofRows
private theorem box23072_10_gram43_left_eq : splitChild? row23072Orientation.signs box23072_10_gram41_right 0 0 1 11 (137605048961452) false = box23072_10_gram43_left := by decide +kernel

private def box23072_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram41_right 0 0 1 11 (137605048961452) true).map Grid.toRows)
private def box23072_10_gram43_right : Option (Grid 12) := box23072_10_gram43_rightRows.map Grid.ofRows
private theorem box23072_10_gram43_right_eq : splitChild? row23072Orientation.signs box23072_10_gram41_right 0 0 1 11 (137605048961452) true = box23072_10_gram43_right := by decide +kernel

private def box23072_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram43_left.bind (run row23072Orientation.signs 6 0x76a261b5651061b061b5b051))).map Grid.toRows)
private def box23072_10_gram44_run0 : Option (Grid 12) := box23072_10_gram44_run0Rows.map Grid.ofRows
private theorem box23072_10_gram44_run0_eq : (box23072_10_gram43_left.bind (run row23072Orientation.signs 6 0x76a261b5651061b061b5b051)) = box23072_10_gram44_run0 := by decide +kernel

private theorem box23072_10_gram44_run : box23072_10_gram43_left.bind (run row23072Orientation.signs 6 0x76a261b5651061b061b5b051) = box23072_10_gram44_run0 :=
  box23072_10_gram44_run0_eq

private def box23072_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram44_run0 0 0 0 5 (186364358596802) false).map Grid.toRows)
private def box23072_10_gram44_left : Option (Grid 12) := box23072_10_gram44_leftRows.map Grid.ofRows
private theorem box23072_10_gram44_left_eq : splitChild? row23072Orientation.signs box23072_10_gram44_run0 0 0 0 5 (186364358596802) false = box23072_10_gram44_left := by decide +kernel

private def box23072_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram44_run0 0 0 0 5 (186364358596802) true).map Grid.toRows)
private def box23072_10_gram44_right : Option (Grid 12) := box23072_10_gram44_rightRows.map Grid.ofRows
private theorem box23072_10_gram44_right_eq : splitChild? row23072Orientation.signs box23072_10_gram44_run0 0 0 0 5 (186364358596802) true = box23072_10_gram44_right := by decide +kernel

private def box23072_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram44_left.bind (run row23072Orientation.signs 32 0x7621764074ba71bab7a8a875a5b1a871a587a18771a4a871a861746174baa187a164716476a2b7818671a8617461a2616490b460712074baa164b7814061b49064902130712032107053406161b06490b9602130321061b5738570626052b051215065105310))).map Grid.toRows)
private def box23072_10_gram45_run0 : Option (Grid 12) := box23072_10_gram45_run0Rows.map Grid.ofRows
private theorem box23072_10_gram45_run0_eq : (box23072_10_gram44_left.bind (run row23072Orientation.signs 32 0x7621764074ba71bab7a8a875a5b1a871a587a18771a4a871a861746174baa187a164716476a2b7818671a8617461a2616490b460712074baa164b7814061b49064902130712032107053406161b06490b9602130321061b5738570626052b051215065105310)) = box23072_10_gram45_run0 := by decide +kernel

private def box23072_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram45_run0.bind (run row23072Orientation.signs 19 0x7621764074ba71bab7a8a875a5b1a871a587a18771a4a871a861746174baa187a164716476a2))).map Grid.toRows)
private def box23072_10_gram45_run32 : Option (Grid 12) := box23072_10_gram45_run32Rows.map Grid.ofRows
private theorem box23072_10_gram45_run32_eq : (box23072_10_gram45_run0.bind (run row23072Orientation.signs 19 0x7621764074ba71bab7a8a875a5b1a871a587a18771a4a871a861746174baa187a164716476a2)) = box23072_10_gram45_run32 := by decide +kernel

private theorem box23072_10_gram45_run : box23072_10_gram44_left.bind (run row23072Orientation.signs 51 0x7621764074ba71bab7a8a875a5b1a871a587a18771a4a871a861746174baa187a164716476a2b7818671a8617461a2616490b460712074baa164b7814061b49064902130712032107053406161b06490b9602130321061b5738570626052b051215065105310) = box23072_10_gram45_run32 :=
  run_from_eq row23072Orientation.signs 32 19 0x7621764074ba71bab7a8a875a5b1a871a587a18771a4a871a861746174baa187a164716476a2b7818671a8617461a2616490b460712074baa164b7814061b49064902130712032107053406161b06490b9602130321061b5738570626052b051215065105310 box23072_10_gram45_run0_eq (box23072_10_gram45_run32_eq)

def box23072_10_gram45 : Tree 12 := .close 51 0x7621764074ba71bab7a8a875a5b1a871a587a18771a4a871a861746174baa187a164716476a2b7818671a8617461a2616490b460712074baa164b7814061b49064902130712032107053406161b06490b9602130321061b5738570626052b051215065105310
private theorem box23072_10_gram45_checked : box23072_10_gram45.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram45_run (by decide +kernel)

private def box23072_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram44_right.bind (run row23072Orientation.signs 3 0x738565105310))).map Grid.toRows)
private def box23072_10_gram46_run0 : Option (Grid 12) := box23072_10_gram46_run0Rows.map Grid.ofRows
private theorem box23072_10_gram46_run0_eq : (box23072_10_gram44_right.bind (run row23072Orientation.signs 3 0x738565105310)) = box23072_10_gram46_run0 := by decide +kernel

private theorem box23072_10_gram46_run : box23072_10_gram44_right.bind (run row23072Orientation.signs 3 0x738565105310) = box23072_10_gram46_run0 :=
  box23072_10_gram46_run0_eq

private def box23072_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram46_run0 0 0 1 11 (126285115951732) false).map Grid.toRows)
private def box23072_10_gram46_left : Option (Grid 12) := box23072_10_gram46_leftRows.map Grid.ofRows
private theorem box23072_10_gram46_left_eq : splitChild? row23072Orientation.signs box23072_10_gram46_run0 0 0 1 11 (126285115951732) false = box23072_10_gram46_left := by decide +kernel

private def box23072_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram46_run0 0 0 1 11 (126285115951732) true).map Grid.toRows)
private def box23072_10_gram46_right : Option (Grid 12) := box23072_10_gram46_rightRows.map Grid.ofRows
private theorem box23072_10_gram46_right_eq : splitChild? row23072Orientation.signs box23072_10_gram46_run0 0 0 1 11 (126285115951732) true = box23072_10_gram46_right := by decide +kernel

private def box23072_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram46_left.bind (run row23072Orientation.signs 8 0xb4906490a164406161b0b96061b5b051))).map Grid.toRows)
private def box23072_10_gram47_run0 : Option (Grid 12) := box23072_10_gram47_run0Rows.map Grid.ofRows
private theorem box23072_10_gram47_run0_eq : (box23072_10_gram46_left.bind (run row23072Orientation.signs 8 0xb4906490a164406161b0b96061b5b051)) = box23072_10_gram47_run0 := by decide +kernel

private theorem box23072_10_gram47_run : box23072_10_gram46_left.bind (run row23072Orientation.signs 8 0xb4906490a164406161b0b96061b5b051) = box23072_10_gram47_run0 :=
  box23072_10_gram47_run0_eq

private def box23072_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram47_run0 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box23072_10_gram47_left : Option (Grid 12) := box23072_10_gram47_leftRows.map Grid.ofRows
private theorem box23072_10_gram47_left_eq : splitChild? row23072Orientation.signs box23072_10_gram47_run0 0 0 0 5 (197108018355788) false = box23072_10_gram47_left := by decide +kernel

private def box23072_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram47_run0 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box23072_10_gram47_right : Option (Grid 12) := box23072_10_gram47_rightRows.map Grid.ofRows
private theorem box23072_10_gram47_right_eq : splitChild? row23072Orientation.signs box23072_10_gram47_run0 0 0 0 5 (197108018355788) true = box23072_10_gram47_right := by decide +kernel

private def box23072_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram47_left.bind (run row23072Orientation.signs 32 0xb175b7a475a471a4a5b174b154b1b7a1b4a1b751a187b7a4a164716474617621b490649074ba71baa187a164b781a861406161b0b4906490b960b72071207153705360527032b261b051325021505310))).map Grid.toRows)
private def box23072_10_gram48_run0 : Option (Grid 12) := box23072_10_gram48_run0Rows.map Grid.ofRows
private theorem box23072_10_gram48_run0_eq : (box23072_10_gram47_left.bind (run row23072Orientation.signs 32 0xb175b7a475a471a4a5b174b154b1b7a1b4a1b751a187b7a4a164716474617621b490649074ba71baa187a164b781a861406161b0b4906490b960b72071207153705360527032b261b051325021505310)) = box23072_10_gram48_run0 := by decide +kernel

private def box23072_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram48_run0.bind (run row23072Orientation.signs 8 0xb175b7a475a471a4a5b174b154b1b7a1))).map Grid.toRows)
private def box23072_10_gram48_run32 : Option (Grid 12) := box23072_10_gram48_run32Rows.map Grid.ofRows
private theorem box23072_10_gram48_run32_eq : (box23072_10_gram48_run0.bind (run row23072Orientation.signs 8 0xb175b7a475a471a4a5b174b154b1b7a1)) = box23072_10_gram48_run32 := by decide +kernel

private theorem box23072_10_gram48_run : box23072_10_gram47_left.bind (run row23072Orientation.signs 40 0xb175b7a475a471a4a5b174b154b1b7a1b4a1b751a187b7a4a164716474617621b490649074ba71baa187a164b781a861406161b0b4906490b960b72071207153705360527032b261b051325021505310) = box23072_10_gram48_run32 :=
  run_from_eq row23072Orientation.signs 32 8 0xb175b7a475a471a4a5b174b154b1b7a1b4a1b751a187b7a4a164716474617621b490649074ba71baa187a164b781a861406161b0b4906490b960b72071207153705360527032b261b051325021505310 box23072_10_gram48_run0_eq (box23072_10_gram48_run32_eq)

def box23072_10_gram48 : Tree 12 := .close 40 0xb175b7a475a471a4a5b174b154b1b7a1b4a1b751a187b7a4a164716474617621b490649074ba71baa187a164b781a861406161b0b4906490b960b72071207153705360527032b261b051325021505310
private theorem box23072_10_gram48_checked : box23072_10_gram48.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram48_run (by decide +kernel)

private def box23072_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram47_right.bind (run row23072Orientation.signs 32 0x764176216490712074ba40b1b4a1b75171baa187b7a471a4a1642153b4a17461b751762161b0b4906490b9607120321074baa187716421536052b78174614061762161b0b49064907120321074baa16471647064215365b26052b781b26140617621b49064907120321074ba71baa1877164b753215365b276a27032a2b1a8617461b261a261406161b0b490b960b7207120321074ba7385b753b2532153705376a27032b261a261b351b051325021505310))).map Grid.toRows)
private def box23072_10_gram49_run0 : Option (Grid 12) := box23072_10_gram49_run0Rows.map Grid.ofRows
private theorem box23072_10_gram49_run0_eq : (box23072_10_gram47_right.bind (run row23072Orientation.signs 32 0x764176216490712074ba40b1b4a1b75171baa187b7a471a4a1642153b4a17461b751762161b0b4906490b9607120321074baa187716421536052b78174614061762161b0b49064907120321074baa16471647064215365b26052b781b26140617621b49064907120321074ba71baa1877164b753215365b276a27032a2b1a8617461b261a261406161b0b490b960b7207120321074ba7385b753b2532153705376a27032b261a261b351b051325021505310)) = box23072_10_gram49_run0 := by decide +kernel

private def box23072_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram49_run0.bind (run row23072Orientation.signs 32 0x764176216490712074ba40b1b4a1b75171baa187b7a471a4a1642153b4a17461b751762161b0b4906490b9607120321074baa187716421536052b78174614061762161b0b49064907120321074baa16471647064215365b26052b781b26140617621b49064907120321074ba71baa1877164))).map Grid.toRows)
private def box23072_10_gram49_run32 : Option (Grid 12) := box23072_10_gram49_run32Rows.map Grid.ofRows
private theorem box23072_10_gram49_run32_eq : (box23072_10_gram49_run0.bind (run row23072Orientation.signs 32 0x764176216490712074ba40b1b4a1b75171baa187b7a471a4a1642153b4a17461b751762161b0b4906490b9607120321074baa187716421536052b78174614061762161b0b49064907120321074baa16471647064215365b26052b781b26140617621b49064907120321074ba71baa1877164)) = box23072_10_gram49_run32 := by decide +kernel

private def box23072_10_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram49_run32.bind (run row23072Orientation.signs 25 0x764176216490712074ba40b1b4a1b75171baa187b7a471a4a1642153b4a17461b751762161b0b4906490b9607120321074ba))).map Grid.toRows)
private def box23072_10_gram49_run64 : Option (Grid 12) := box23072_10_gram49_run64Rows.map Grid.ofRows
private theorem box23072_10_gram49_run64_eq : (box23072_10_gram49_run32.bind (run row23072Orientation.signs 25 0x764176216490712074ba40b1b4a1b75171baa187b7a471a4a1642153b4a17461b751762161b0b4906490b9607120321074ba)) = box23072_10_gram49_run64 := by decide +kernel

private theorem box23072_10_gram49_run : box23072_10_gram47_right.bind (run row23072Orientation.signs 89 0x764176216490712074ba40b1b4a1b75171baa187b7a471a4a1642153b4a17461b751762161b0b4906490b9607120321074baa187716421536052b78174614061762161b0b49064907120321074baa16471647064215365b26052b781b26140617621b49064907120321074ba71baa1877164b753215365b276a27032a2b1a8617461b261a261406161b0b490b960b7207120321074ba7385b753b2532153705376a27032b261a261b351b051325021505310) = box23072_10_gram49_run64 :=
  run_from_eq row23072Orientation.signs 32 57 0x764176216490712074ba40b1b4a1b75171baa187b7a471a4a1642153b4a17461b751762161b0b4906490b9607120321074baa187716421536052b78174614061762161b0b49064907120321074baa16471647064215365b26052b781b26140617621b49064907120321074ba71baa1877164b753215365b276a27032a2b1a8617461b261a261406161b0b490b960b7207120321074ba7385b753b2532153705376a27032b261a261b351b051325021505310 box23072_10_gram49_run0_eq (run_from_eq row23072Orientation.signs 32 25 0x764176216490712074ba40b1b4a1b75171baa187b7a471a4a1642153b4a17461b751762161b0b4906490b9607120321074baa187716421536052b78174614061762161b0b49064907120321074baa16471647064215365b26052b781b26140617621b49064907120321074ba71baa1877164 box23072_10_gram49_run32_eq (box23072_10_gram49_run64_eq))

def box23072_10_gram49 : Tree 12 := .close 89 0x764176216490712074ba40b1b4a1b75171baa187b7a471a4a1642153b4a17461b751762161b0b4906490b9607120321074baa187716421536052b78174614061762161b0b49064907120321074baa16471647064215365b26052b781b26140617621b49064907120321074ba71baa1877164b753215365b276a27032a2b1a8617461b261a261406161b0b490b960b7207120321074ba7385b753b2532153705376a27032b261a261b351b051325021505310
private theorem box23072_10_gram49_checked : box23072_10_gram49.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box23072_10_gram49_run (by decide +kernel)

def box23072_10_gram47 : Tree 12 := .split 8 0xb4906490a164406161b0b96061b5b051 0 5 (197108018355788) box23072_10_gram48 box23072_10_gram49
private theorem box23072_10_gram47_checked : box23072_10_gram47.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box23072_10_gram47_run box23072_10_gram47_left_eq box23072_10_gram47_right_eq box23072_10_gram48_checked box23072_10_gram49_checked

private def box23072_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram46_right.bind (run row23072Orientation.signs 32 0x74ba716465b2b781746170617621712074ba21b57164b7817461b2617061712074ba21b571642153b7817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b5a16471642153b78176817461b2617061b49064907120321074ba21b571642153b78176817461b26170617120321074ba21b57164215376817461b26170614061b49064907120321074ba21b57164215376817461b26170614061b49064907120321074ba21b5b25321537032b26140613210215376a286b161b0b490b96061b5b753a261b351b251b051))).map Grid.toRows)
private def box23072_10_gram50_run0 : Option (Grid 12) := box23072_10_gram50_run0Rows.map Grid.ofRows
private theorem box23072_10_gram50_run0_eq : (box23072_10_gram46_right.bind (run row23072Orientation.signs 32 0x74ba716465b2b781746170617621712074ba21b57164b7817461b2617061712074ba21b571642153b7817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b5a16471642153b78176817461b2617061b49064907120321074ba21b571642153b78176817461b26170617120321074ba21b57164215376817461b26170614061b49064907120321074ba21b57164215376817461b26170614061b49064907120321074ba21b5b25321537032b26140613210215376a286b161b0b490b96061b5b753a261b351b251b051)) = box23072_10_gram50_run0 := by decide +kernel

private def box23072_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram50_run0.bind (run row23072Orientation.signs 32 0x74ba716465b2b781746170617621712074ba21b57164b7817461b2617061712074ba21b571642153b7817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b5a16471642153b78176817461b2617061b49064907120321074ba21b571642153b78176817461b26170617120321074ba21b57164215376817461b26170614061b49064907120321074ba))).map Grid.toRows)
private def box23072_10_gram50_run32 : Option (Grid 12) := box23072_10_gram50_run32Rows.map Grid.ofRows
private theorem box23072_10_gram50_run32_eq : (box23072_10_gram50_run0.bind (run row23072Orientation.signs 32 0x74ba716465b2b781746170617621712074ba21b57164b7817461b2617061712074ba21b571642153b7817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b5a16471642153b78176817461b2617061b49064907120321074ba21b571642153b78176817461b26170617120321074ba21b57164215376817461b26170614061b49064907120321074ba)) = box23072_10_gram50_run32 := by decide +kernel

private def box23072_10_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram50_run32.bind (run row23072Orientation.signs 32 0x74ba716465b2b781746170617621712074ba21b57164b7817461b2617061712074ba21b571642153b7817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b5a16471642153b7817681))).map Grid.toRows)
private def box23072_10_gram50_run64 : Option (Grid 12) := box23072_10_gram50_run64Rows.map Grid.ofRows
private theorem box23072_10_gram50_run64_eq : (box23072_10_gram50_run32.bind (run row23072Orientation.signs 32 0x74ba716465b2b781746170617621712074ba21b57164b7817461b2617061712074ba21b571642153b7817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b5a16471642153b7817681)) = box23072_10_gram50_run64 := by decide +kernel

private def box23072_10_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram50_run64.bind (run row23072Orientation.signs 23 0x74ba716465b2b781746170617621712074ba21b57164b7817461b2617061712074ba21b571642153b7817461b261))).map Grid.toRows)
private def box23072_10_gram50_run96 : Option (Grid 12) := box23072_10_gram50_run96Rows.map Grid.ofRows
private theorem box23072_10_gram50_run96_eq : (box23072_10_gram50_run64.bind (run row23072Orientation.signs 23 0x74ba716465b2b781746170617621712074ba21b57164b7817461b2617061712074ba21b571642153b7817461b261)) = box23072_10_gram50_run96 := by decide +kernel

private theorem box23072_10_gram50_run : box23072_10_gram46_right.bind (run row23072Orientation.signs 119 0x74ba716465b2b781746170617621712074ba21b57164b7817461b2617061712074ba21b571642153b7817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b5a16471642153b78176817461b2617061b49064907120321074ba21b571642153b78176817461b26170617120321074ba21b57164215376817461b26170614061b49064907120321074ba21b57164215376817461b26170614061b49064907120321074ba21b5b25321537032b26140613210215376a286b161b0b490b96061b5b753a261b351b251b051) = box23072_10_gram50_run96 :=
  run_from_eq row23072Orientation.signs 32 87 0x74ba716465b2b781746170617621712074ba21b57164b7817461b2617061712074ba21b571642153b7817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b5a16471642153b78176817461b2617061b49064907120321074ba21b571642153b78176817461b26170617120321074ba21b57164215376817461b26170614061b49064907120321074ba21b57164215376817461b26170614061b49064907120321074ba21b5b25321537032b26140613210215376a286b161b0b490b96061b5b753a261b351b251b051 box23072_10_gram50_run0_eq (run_from_eq row23072Orientation.signs 32 55 0x74ba716465b2b781746170617621712074ba21b57164b7817461b2617061712074ba21b571642153b7817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b5a16471642153b78176817461b2617061b49064907120321074ba21b571642153b78176817461b26170617120321074ba21b57164215376817461b26170614061b49064907120321074ba box23072_10_gram50_run32_eq (run_from_eq row23072Orientation.signs 32 23 0x74ba716465b2b781746170617621712074ba21b57164b7817461b2617061712074ba21b571642153b7817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b5a16471642153b7817681 box23072_10_gram50_run64_eq (box23072_10_gram50_run96_eq)))

private def box23072_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram50_run96 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box23072_10_gram50_left : Option (Grid 12) := box23072_10_gram50_leftRows.map Grid.ofRows
private theorem box23072_10_gram50_left_eq : splitChild? row23072Orientation.signs box23072_10_gram50_run96 0 0 0 5 (197108018355788) false = box23072_10_gram50_left := by decide +kernel

private def box23072_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram50_run96 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box23072_10_gram50_right : Option (Grid 12) := box23072_10_gram50_rightRows.map Grid.ofRows
private theorem box23072_10_gram50_right_eq : splitChild? row23072Orientation.signs box23072_10_gram50_run96 0 0 0 5 (197108018355788) true = box23072_10_gram50_right := by decide +kernel

private def box23072_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram50_left.bind (run row23072Orientation.signs 28 0xb1a7a18771b5b7a4a16471647461b751762161b0b4906490b960b460712074ba71baa18721b5b7536052a861b761b261b351b05121505310))).map Grid.toRows)
private def box23072_10_gram51_run0 : Option (Grid 12) := box23072_10_gram51_run0Rows.map Grid.ofRows
private theorem box23072_10_gram51_run0_eq : (box23072_10_gram50_left.bind (run row23072Orientation.signs 28 0xb1a7a18771b5b7a4a16471647461b751762161b0b4906490b960b460712074ba71baa18721b5b7536052a861b761b261b351b05121505310)) = box23072_10_gram51_run0 := by decide +kernel

private theorem box23072_10_gram51_run : box23072_10_gram50_left.bind (run row23072Orientation.signs 28 0xb1a7a18771b5b7a4a16471647461b751762161b0b4906490b960b460712074ba71baa18721b5b7536052a861b761b261b351b05121505310) = box23072_10_gram51_run0 :=
  box23072_10_gram51_run0_eq

def box23072_10_gram51 : Tree 12 := .close 28 0xb1a7a18771b5b7a4a16471647461b751762161b0b4906490b960b460712074ba71baa18721b5b7536052a861b761b261b351b05121505310
private theorem box23072_10_gram51_checked : box23072_10_gram51.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram51_run (by decide +kernel)

private def box23072_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram50_right.bind (run row23072Orientation.signs 32 0x76416490712074ba215360524061b751762161b0b4906490b9607120321071baa1877164b753215365b26052a861b7617461b261b351b05176213250215071205310))).map Grid.toRows)
private def box23072_10_gram52_run0 : Option (Grid 12) := box23072_10_gram52_run0Rows.map Grid.ofRows
private theorem box23072_10_gram52_run0_eq : (box23072_10_gram50_right.bind (run row23072Orientation.signs 32 0x76416490712074ba215360524061b751762161b0b4906490b9607120321071baa1877164b753215365b26052a861b7617461b261b351b05176213250215071205310)) = box23072_10_gram52_run0 := by decide +kernel

private def box23072_10_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram52_run0.bind (run row23072Orientation.signs 1 0x7641))).map Grid.toRows)
private def box23072_10_gram52_run32 : Option (Grid 12) := box23072_10_gram52_run32Rows.map Grid.ofRows
private theorem box23072_10_gram52_run32_eq : (box23072_10_gram52_run0.bind (run row23072Orientation.signs 1 0x7641)) = box23072_10_gram52_run32 := by decide +kernel

private theorem box23072_10_gram52_run : box23072_10_gram50_right.bind (run row23072Orientation.signs 33 0x76416490712074ba215360524061b751762161b0b4906490b9607120321071baa1877164b753215365b26052a861b7617461b261b351b05176213250215071205310) = box23072_10_gram52_run32 :=
  run_from_eq row23072Orientation.signs 32 1 0x76416490712074ba215360524061b751762161b0b4906490b9607120321071baa1877164b753215365b26052a861b7617461b261b351b05176213250215071205310 box23072_10_gram52_run0_eq (box23072_10_gram52_run32_eq)

def box23072_10_gram52 : Tree 12 := .close 33 0x76416490712074ba215360524061b751762161b0b4906490b9607120321071baa1877164b753215365b26052a861b7617461b261b351b05176213250215071205310
private theorem box23072_10_gram52_checked : box23072_10_gram52.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box23072_10_gram52_run (by decide +kernel)

def box23072_10_gram50 : Tree 12 := .split 119 0x74ba716465b2b781746170617621712074ba21b57164b7817461b2617061712074ba21b571642153b7817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b571642153b78176817461b26170617120321074ba21b5a16471642153b78176817461b2617061b49064907120321074ba21b571642153b78176817461b26170617120321074ba21b57164215376817461b26170614061b49064907120321074ba21b57164215376817461b26170614061b49064907120321074ba21b5b25321537032b26140613210215376a286b161b0b490b96061b5b753a261b351b251b051 0 5 (197108018355788) box23072_10_gram51 box23072_10_gram52
private theorem box23072_10_gram50_checked : box23072_10_gram50.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram50_run box23072_10_gram50_left_eq box23072_10_gram50_right_eq box23072_10_gram51_checked box23072_10_gram52_checked

def box23072_10_gram46 : Tree 12 := .split 3 0x738565105310 1 11 (126285115951732) box23072_10_gram47 box23072_10_gram50
private theorem box23072_10_gram46_checked : box23072_10_gram46.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram46_run box23072_10_gram46_left_eq box23072_10_gram46_right_eq box23072_10_gram47_checked box23072_10_gram50_checked

def box23072_10_gram44 : Tree 12 := .split 6 0x76a261b5651061b061b5b051 0 5 (186364358596802) box23072_10_gram45 box23072_10_gram46
private theorem box23072_10_gram44_checked : box23072_10_gram44.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box23072_10_gram44_run box23072_10_gram44_left_eq box23072_10_gram44_right_eq box23072_10_gram45_checked box23072_10_gram46_checked

private def box23072_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram43_right.bind (run row23072Orientation.signs 29 0x61b521b5b253215365b2b2617061321021b5b25321537681b2617120321061b521b5215365b286b1b26161b565b261b0b2537032b351b251b051))).map Grid.toRows)
private def box23072_10_gram53_run0 : Option (Grid 12) := box23072_10_gram53_run0Rows.map Grid.ofRows
private theorem box23072_10_gram53_run0_eq : (box23072_10_gram43_right.bind (run row23072Orientation.signs 29 0x61b521b5b253215365b2b2617061321021b5b25321537681b2617120321061b521b5215365b286b1b26161b565b261b0b2537032b351b251b051)) = box23072_10_gram53_run0 := by decide +kernel

private theorem box23072_10_gram53_run : box23072_10_gram43_right.bind (run row23072Orientation.signs 29 0x61b521b5b253215365b2b2617061321021b5b25321537681b2617120321061b521b5215365b286b1b26161b565b261b0b2537032b351b251b051) = box23072_10_gram53_run0 :=
  box23072_10_gram53_run0_eq

private def box23072_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram53_run0 0 0 0 5 (186364358596802) false).map Grid.toRows)
private def box23072_10_gram53_left : Option (Grid 12) := box23072_10_gram53_leftRows.map Grid.ofRows
private theorem box23072_10_gram53_left_eq : splitChild? row23072Orientation.signs box23072_10_gram53_run0 0 0 0 5 (186364358596802) false = box23072_10_gram53_left := by decide +kernel

private def box23072_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram53_run0 0 0 0 5 (186364358596802) true).map Grid.toRows)
private def box23072_10_gram53_right : Option (Grid 12) := box23072_10_gram53_rightRows.map Grid.ofRows
private theorem box23072_10_gram53_right_eq : splitChild? row23072Orientation.signs box23072_10_gram53_run0 0 0 0 5 (186364358596802) true = box23072_10_gram53_right := by decide +kernel

private def box23072_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram53_left.bind (run row23072Orientation.signs 32 0x762121b076407120612074ba71ba21b5a164b73270327461b2614061b32161b021b0b4906490b960b7207120321061b521b57385b25365b2706260527681b261b061b351b251b0512150712053103210))).map Grid.toRows)
private def box23072_10_gram54_run0 : Option (Grid 12) := box23072_10_gram54_run0Rows.map Grid.ofRows
private theorem box23072_10_gram54_run0_eq : (box23072_10_gram53_left.bind (run row23072Orientation.signs 32 0x762121b076407120612074ba71ba21b5a164b73270327461b2614061b32161b021b0b4906490b960b7207120321061b521b57385b25365b2706260527681b261b061b351b251b0512150712053103210)) = box23072_10_gram54_run0 := by decide +kernel

private def box23072_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram54_run0.bind (run row23072Orientation.signs 8 0x762121b076407120612074ba71ba21b5))).map Grid.toRows)
private def box23072_10_gram54_run32 : Option (Grid 12) := box23072_10_gram54_run32Rows.map Grid.ofRows
private theorem box23072_10_gram54_run32_eq : (box23072_10_gram54_run0.bind (run row23072Orientation.signs 8 0x762121b076407120612074ba71ba21b5)) = box23072_10_gram54_run32 := by decide +kernel

private theorem box23072_10_gram54_run : box23072_10_gram53_left.bind (run row23072Orientation.signs 40 0x762121b076407120612074ba71ba21b5a164b73270327461b2614061b32161b021b0b4906490b960b7207120321061b521b57385b25365b2706260527681b261b061b351b251b0512150712053103210) = box23072_10_gram54_run32 :=
  run_from_eq row23072Orientation.signs 32 8 0x762121b076407120612074ba71ba21b5a164b73270327461b2614061b32161b021b0b4906490b960b7207120321061b521b57385b25365b2706260527681b261b061b351b251b0512150712053103210 box23072_10_gram54_run0_eq (box23072_10_gram54_run32_eq)

def box23072_10_gram54 : Tree 12 := .close 40 0x762121b076407120612074ba71ba21b5a164b73270327461b2614061b32161b021b0b4906490b960b7207120321061b521b57385b25365b2706260527681b261b061b351b251b0512150712053103210
private theorem box23072_10_gram54_checked : box23072_10_gram54.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram54_run (by decide +kernel)

private def box23072_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram53_right.bind (run row23072Orientation.signs 32 0x764074ba4061b751705161b0b4906490712061b521b57164215365b260527461b2614061762161b064907120321074ba61b521b57164b253215365b260527461b2614061b751762161b0b49064907120321061b521b571647064b253215365b2605276817461b26140617120321074ba71ba61b521b5a164b753b253215365b2703286b17681b261b490b960b7207120321061b521b57385b253215365b2b261b351b05153103210))).map Grid.toRows)
private def box23072_10_gram55_run0 : Option (Grid 12) := box23072_10_gram55_run0Rows.map Grid.ofRows
private theorem box23072_10_gram55_run0_eq : (box23072_10_gram53_right.bind (run row23072Orientation.signs 32 0x764074ba4061b751705161b0b4906490712061b521b57164215365b260527461b2614061762161b064907120321074ba61b521b57164b253215365b260527461b2614061b751762161b0b49064907120321061b521b571647064b253215365b2605276817461b26140617120321074ba71ba61b521b5a164b753b253215365b2703286b17681b261b490b960b7207120321061b521b57385b253215365b2b261b351b05153103210)) = box23072_10_gram55_run0 := by decide +kernel

private def box23072_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram55_run0.bind (run row23072Orientation.signs 32 0x764074ba4061b751705161b0b4906490712061b521b57164215365b260527461b2614061762161b064907120321074ba61b521b57164b253215365b260527461b2614061b751762161b0b49064907120321061b521b571647064b253215365b2605276817461b261))).map Grid.toRows)
private def box23072_10_gram55_run32 : Option (Grid 12) := box23072_10_gram55_run32Rows.map Grid.ofRows
private theorem box23072_10_gram55_run32_eq : (box23072_10_gram55_run0.bind (run row23072Orientation.signs 32 0x764074ba4061b751705161b0b4906490712061b521b57164215365b260527461b2614061762161b064907120321074ba61b521b57164b253215365b260527461b2614061b751762161b0b49064907120321061b521b571647064b253215365b2605276817461b261)) = box23072_10_gram55_run32 := by decide +kernel

private def box23072_10_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram55_run32.bind (run row23072Orientation.signs 20 0x764074ba4061b751705161b0b4906490712061b521b57164215365b260527461b2614061762161b0))).map Grid.toRows)
private def box23072_10_gram55_run64 : Option (Grid 12) := box23072_10_gram55_run64Rows.map Grid.ofRows
private theorem box23072_10_gram55_run64_eq : (box23072_10_gram55_run32.bind (run row23072Orientation.signs 20 0x764074ba4061b751705161b0b4906490712061b521b57164215365b260527461b2614061762161b0)) = box23072_10_gram55_run64 := by decide +kernel

private theorem box23072_10_gram55_run : box23072_10_gram53_right.bind (run row23072Orientation.signs 84 0x764074ba4061b751705161b0b4906490712061b521b57164215365b260527461b2614061762161b064907120321074ba61b521b57164b253215365b260527461b2614061b751762161b0b49064907120321061b521b571647064b253215365b2605276817461b26140617120321074ba71ba61b521b5a164b753b253215365b2703286b17681b261b490b960b7207120321061b521b57385b253215365b2b261b351b05153103210) = box23072_10_gram55_run64 :=
  run_from_eq row23072Orientation.signs 32 52 0x764074ba4061b751705161b0b4906490712061b521b57164215365b260527461b2614061762161b064907120321074ba61b521b57164b253215365b260527461b2614061b751762161b0b49064907120321061b521b571647064b253215365b2605276817461b26140617120321074ba71ba61b521b5a164b753b253215365b2703286b17681b261b490b960b7207120321061b521b57385b253215365b2b261b351b05153103210 box23072_10_gram55_run0_eq (run_from_eq row23072Orientation.signs 32 20 0x764074ba4061b751705161b0b4906490712061b521b57164215365b260527461b2614061762161b064907120321074ba61b521b57164b253215365b260527461b2614061b751762161b0b49064907120321061b521b571647064b253215365b2605276817461b261 box23072_10_gram55_run32_eq (box23072_10_gram55_run64_eq))

def box23072_10_gram55 : Tree 12 := .close 84 0x764074ba4061b751705161b0b4906490712061b521b57164215365b260527461b2614061762161b064907120321074ba61b521b57164b253215365b260527461b2614061b751762161b0b49064907120321061b521b571647064b253215365b2605276817461b26140617120321074ba71ba61b521b5a164b753b253215365b2703286b17681b261b490b960b7207120321061b521b57385b253215365b2b261b351b05153103210
private theorem box23072_10_gram55_checked : box23072_10_gram55.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box23072_10_gram55_run (by decide +kernel)

def box23072_10_gram53 : Tree 12 := .split 29 0x61b521b5b253215365b2b2617061321021b5b25321537681b2617120321061b521b5215365b286b1b26161b565b261b0b2537032b351b251b051 0 5 (186364358596802) box23072_10_gram54 box23072_10_gram55
private theorem box23072_10_gram53_checked : box23072_10_gram53.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram53_run box23072_10_gram53_left_eq box23072_10_gram53_right_eq box23072_10_gram54_checked box23072_10_gram55_checked

def box23072_10_gram43 : Tree 12 := .split 0 0x0 1 11 (137605048961452) box23072_10_gram44 box23072_10_gram53
private theorem box23072_10_gram43_checked : box23072_10_gram43.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram43_run box23072_10_gram43_left_eq box23072_10_gram43_right_eq box23072_10_gram44_checked box23072_10_gram53_checked

def box23072_10_gram41 : Tree 12 := .split 3 0x54b1b460b051 0 5 (164877039078830) box23072_10_gram42 box23072_10_gram43
private theorem box23072_10_gram41_checked : box23072_10_gram41.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box23072_10_gram41_run box23072_10_gram41_left_eq box23072_10_gram41_right_eq box23072_10_gram42_checked box23072_10_gram43_checked

private def box23072_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram40_right.bind (run row23072Orientation.signs 4 0x65b2b253b351b251))).map Grid.toRows)
private def box23072_10_gram56_run0 : Option (Grid 12) := box23072_10_gram56_run0Rows.map Grid.ofRows
private theorem box23072_10_gram56_run0_eq : (box23072_10_gram40_right.bind (run row23072Orientation.signs 4 0x65b2b253b351b251)) = box23072_10_gram56_run0 := by decide +kernel

private theorem box23072_10_gram56_run : box23072_10_gram40_right.bind (run row23072Orientation.signs 4 0x65b2b253b351b251) = box23072_10_gram56_run0 :=
  box23072_10_gram56_run0_eq

private def box23072_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram56_run0 0 0 0 5 (164877039078830) false).map Grid.toRows)
private def box23072_10_gram56_left : Option (Grid 12) := box23072_10_gram56_leftRows.map Grid.ofRows
private theorem box23072_10_gram56_left_eq : splitChild? row23072Orientation.signs box23072_10_gram56_run0 0 0 0 5 (164877039078830) false = box23072_10_gram56_left := by decide +kernel

private def box23072_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram56_run0 0 0 0 5 (164877039078830) true).map Grid.toRows)
private def box23072_10_gram56_right : Option (Grid 12) := box23072_10_gram56_rightRows.map Grid.ofRows
private theorem box23072_10_gram56_right_eq : splitChild? row23072Orientation.signs box23072_10_gram56_run0 0 0 0 5 (164877039078830) true = box23072_10_gram56_right := by decide +kernel

private def box23072_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram56_left.bind (run row23072Orientation.signs 6 0x521021b6b253615221505310))).map Grid.toRows)
private def box23072_10_gram57_run0 : Option (Grid 12) := box23072_10_gram57_run0Rows.map Grid.ofRows
private theorem box23072_10_gram57_run0_eq : (box23072_10_gram56_left.bind (run row23072Orientation.signs 6 0x521021b6b253615221505310)) = box23072_10_gram57_run0 := by decide +kernel

private theorem box23072_10_gram57_run : box23072_10_gram56_left.bind (run row23072Orientation.signs 6 0x521021b6b253615221505310) = box23072_10_gram57_run0 :=
  box23072_10_gram57_run0_eq

def box23072_10_gram57 : Tree 12 := .close 6 0x521021b6b253615221505310
private theorem box23072_10_gram57_checked : box23072_10_gram57.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram57_run (by decide +kernel)

private def box23072_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram56_right.bind (run row23072Orientation.signs 31 0xb265b25365b2b062b05132b0b130b265b25365b2b06232b0b265b25365b2b06232b0b253b05132b0b130b26565b2b062b25332b0b062b253b351b0515310))).map Grid.toRows)
private def box23072_10_gram58_run0 : Option (Grid 12) := box23072_10_gram58_run0Rows.map Grid.ofRows
private theorem box23072_10_gram58_run0_eq : (box23072_10_gram56_right.bind (run row23072Orientation.signs 31 0xb265b25365b2b062b05132b0b130b265b25365b2b06232b0b265b25365b2b06232b0b253b05132b0b130b26565b2b062b25332b0b062b253b351b0515310)) = box23072_10_gram58_run0 := by decide +kernel

private theorem box23072_10_gram58_run : box23072_10_gram56_right.bind (run row23072Orientation.signs 31 0xb265b25365b2b062b05132b0b130b265b25365b2b06232b0b265b25365b2b06232b0b253b05132b0b130b26565b2b062b25332b0b062b253b351b0515310) = box23072_10_gram58_run0 :=
  box23072_10_gram58_run0_eq

private def box23072_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram58_run0 0 0 0 5 (186364358596802) false).map Grid.toRows)
private def box23072_10_gram58_left : Option (Grid 12) := box23072_10_gram58_leftRows.map Grid.ofRows
private theorem box23072_10_gram58_left_eq : splitChild? row23072Orientation.signs box23072_10_gram58_run0 0 0 0 5 (186364358596802) false = box23072_10_gram58_left := by decide +kernel

private def box23072_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_10_gram58_run0 0 0 0 5 (186364358596802) true).map Grid.toRows)
private def box23072_10_gram58_right : Option (Grid 12) := box23072_10_gram58_rightRows.map Grid.ofRows
private theorem box23072_10_gram58_right_eq : splitChild? row23072Orientation.signs box23072_10_gram58_run0 0 0 0 5 (186364358596802) true = box23072_10_gram58_right := by decide +kernel

private def box23072_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram58_left.bind (run row23072Orientation.signs 7 0x52b662b5b25365b2b35132b05310))).map Grid.toRows)
private def box23072_10_gram59_run0 : Option (Grid 12) := box23072_10_gram59_run0Rows.map Grid.ofRows
private theorem box23072_10_gram59_run0_eq : (box23072_10_gram58_left.bind (run row23072Orientation.signs 7 0x52b662b5b25365b2b35132b05310)) = box23072_10_gram59_run0 := by decide +kernel

private theorem box23072_10_gram59_run : box23072_10_gram58_left.bind (run row23072Orientation.signs 7 0x52b662b5b25365b2b35132b05310) = box23072_10_gram59_run0 :=
  box23072_10_gram59_run0_eq

def box23072_10_gram59 : Tree 12 := .close 7 0x52b662b5b25365b2b35132b05310
private theorem box23072_10_gram59_checked : box23072_10_gram59.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box23072_10_gram59_run (by decide +kernel)

private def box23072_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_10_gram58_right.bind (run row23072Orientation.signs 10 0x62b5b25365b2b362635232b663b5b253b3515310))).map Grid.toRows)
private def box23072_10_gram60_run0 : Option (Grid 12) := box23072_10_gram60_run0Rows.map Grid.ofRows
private theorem box23072_10_gram60_run0_eq : (box23072_10_gram58_right.bind (run row23072Orientation.signs 10 0x62b5b25365b2b362635232b663b5b253b3515310)) = box23072_10_gram60_run0 := by decide +kernel

private theorem box23072_10_gram60_run : box23072_10_gram58_right.bind (run row23072Orientation.signs 10 0x62b5b25365b2b362635232b663b5b253b3515310) = box23072_10_gram60_run0 :=
  box23072_10_gram60_run0_eq

def box23072_10_gram60 : Tree 12 := .close 10 0x62b5b25365b2b362635232b663b5b253b3515310
private theorem box23072_10_gram60_checked : box23072_10_gram60.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box23072_10_gram60_run (by decide +kernel)

def box23072_10_gram58 : Tree 12 := .split 31 0xb265b25365b2b062b05132b0b130b265b25365b2b06232b0b265b25365b2b06232b0b253b05132b0b130b26565b2b062b25332b0b062b253b351b0515310 0 5 (186364358596802) box23072_10_gram59 box23072_10_gram60
private theorem box23072_10_gram58_checked : box23072_10_gram58.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram58_run box23072_10_gram58_left_eq box23072_10_gram58_right_eq box23072_10_gram59_checked box23072_10_gram60_checked

def box23072_10_gram56 : Tree 12 := .split 4 0x65b2b253b351b251 0 5 (164877039078830) box23072_10_gram57 box23072_10_gram58
private theorem box23072_10_gram56_checked : box23072_10_gram56.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram56_run box23072_10_gram56_left_eq box23072_10_gram56_right_eq box23072_10_gram57_checked box23072_10_gram58_checked

def box23072_10_gram40 : Tree 12 := .split 17 0x50212130321021532130321021532130321021532130321021533210215321303210 1 11 (160244914980893) box23072_10_gram41 box23072_10_gram56
theorem box23072_10_gram40_checked : box23072_10_gram40.checkToFrom row23072Orientation.signs (fun _ => false) box23072_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_10_gram40_run box23072_10_gram40_left_eq box23072_10_gram40_right_eq box23072_10_gram41_checked box23072_10_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

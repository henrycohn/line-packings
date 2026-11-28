module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box11.Bounds

/-! # Gram checks for row 23860 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram0_right.bind (run row23860Orientation.signs 14 0x32102153213032102153502121303210215321303210215321303210))).map Grid.toRows)
private def box23860_11_gram40_run0 : Option (Grid 12) := box23860_11_gram40_run0Rows.map Grid.ofRows
private theorem box23860_11_gram40_run0_eq : (box23860_11_gram0_right.bind (run row23860Orientation.signs 14 0x32102153213032102153502121303210215321303210215321303210)) = box23860_11_gram40_run0 := by decide +kernel

private theorem box23860_11_gram40_run : box23860_11_gram0_right.bind (run row23860Orientation.signs 14 0x32102153213032102153502121303210215321303210215321303210) = box23860_11_gram40_run0 :=
  box23860_11_gram40_run0_eq

private def box23860_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram40_run0 0 0 1 11 (159384271114961) false).map Grid.toRows)
private def box23860_11_gram40_left : Option (Grid 12) := box23860_11_gram40_leftRows.map Grid.ofRows
private theorem box23860_11_gram40_left_eq : splitChild? row23860Orientation.signs box23860_11_gram40_run0 0 0 1 11 (159384271114961) false = box23860_11_gram40_left := by decide +kernel

private def box23860_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram40_run0 0 0 1 11 (159384271114961) true).map Grid.toRows)
private def box23860_11_gram40_right : Option (Grid 12) := box23860_11_gram40_rightRows.map Grid.ofRows
private theorem box23860_11_gram40_right_eq : splitChild? row23860Orientation.signs box23860_11_gram40_run0 0 0 1 11 (159384271114961) true = box23860_11_gram40_right := by decide +kernel

private def box23860_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram40_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_11_gram41_run0 : Option (Grid 12) := box23860_11_gram41_run0Rows.map Grid.ofRows
private theorem box23860_11_gram41_run0_eq : (box23860_11_gram40_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_11_gram41_run0 := by decide +kernel

private theorem box23860_11_gram41_run : box23860_11_gram40_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_11_gram41_run0 :=
  box23860_11_gram41_run0_eq

private def box23860_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram41_run0 0 0 0 5 (164834016150082) false).map Grid.toRows)
private def box23860_11_gram41_left : Option (Grid 12) := box23860_11_gram41_leftRows.map Grid.ofRows
private theorem box23860_11_gram41_left_eq : splitChild? row23860Orientation.signs box23860_11_gram41_run0 0 0 0 5 (164834016150082) false = box23860_11_gram41_left := by decide +kernel

private def box23860_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram41_run0 0 0 0 5 (164834016150082) true).map Grid.toRows)
private def box23860_11_gram41_right : Option (Grid 12) := box23860_11_gram41_rightRows.map Grid.ofRows
private theorem box23860_11_gram41_right_eq : splitChild? row23860Orientation.signs box23860_11_gram41_run0 0 0 0 5 (164834016150082) true = box23860_11_gram41_right := by decide +kernel

private def box23860_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram41_left.bind (run row23860Orientation.signs 32 0x74a994a797a497537532956094609540654074205310421073857053956260527532405192315021946054604260916021305320321061b57385605221506540))).map Grid.toRows)
private def box23860_11_gram42_run0 : Option (Grid 12) := box23860_11_gram42_run0Rows.map Grid.ofRows
private theorem box23860_11_gram42_run0_eq : (box23860_11_gram41_left.bind (run row23860Orientation.signs 32 0x74a994a797a497537532956094609540654074205310421073857053956260527532405192315021946054604260916021305320321061b57385605221506540)) = box23860_11_gram42_run0 := by decide +kernel

private theorem box23860_11_gram42_run : box23860_11_gram41_left.bind (run row23860Orientation.signs 32 0x74a994a797a497537532956094609540654074205310421073857053956260527532405192315021946054604260916021305320321061b57385605221506540) = box23860_11_gram42_run0 :=
  box23860_11_gram42_run0_eq

def box23860_11_gram42 : Tree 12 := .close 32 0x74a994a797a497537532956094609540654074205310421073857053956260527532405192315021946054604260916021305320321061b57385605221506540
private theorem box23860_11_gram42_checked : box23860_11_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram42_run (by decide +kernel)

private theorem box23860_11_gram43_run : box23860_11_gram41_right.bind (run row23860Orientation.signs 0 0x0) = box23860_11_gram41_right :=
  run_from_zero row23860Orientation.signs 0 box23860_11_gram41_right

private def box23860_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram41_right 0 0 1 11 (136074157382387) false).map Grid.toRows)
private def box23860_11_gram43_left : Option (Grid 12) := box23860_11_gram43_leftRows.map Grid.ofRows
private theorem box23860_11_gram43_left_eq : splitChild? row23860Orientation.signs box23860_11_gram41_right 0 0 1 11 (136074157382387) false = box23860_11_gram43_left := by decide +kernel

private def box23860_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram41_right 0 0 1 11 (136074157382387) true).map Grid.toRows)
private def box23860_11_gram43_right : Option (Grid 12) := box23860_11_gram43_rightRows.map Grid.ofRows
private theorem box23860_11_gram43_right_eq : splitChild? row23860Orientation.signs box23860_11_gram41_right 0 0 1 11 (136074157382387) true = box23860_11_gram43_right := by decide +kernel

private def box23860_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram43_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
private def box23860_11_gram44_run0 : Option (Grid 12) := box23860_11_gram44_run0Rows.map Grid.ofRows
private theorem box23860_11_gram44_run0_eq : (box23860_11_gram43_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_11_gram44_run0 := by decide +kernel

private theorem box23860_11_gram44_run : box23860_11_gram43_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_11_gram44_run0 :=
  box23860_11_gram44_run0_eq

private def box23860_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram44_run0 0 0 0 5 (185419257365096) false).map Grid.toRows)
private def box23860_11_gram44_left : Option (Grid 12) := box23860_11_gram44_leftRows.map Grid.ofRows
private theorem box23860_11_gram44_left_eq : splitChild? row23860Orientation.signs box23860_11_gram44_run0 0 0 0 5 (185419257365096) false = box23860_11_gram44_left := by decide +kernel

private def box23860_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram44_run0 0 0 0 5 (185419257365096) true).map Grid.toRows)
private def box23860_11_gram44_right : Option (Grid 12) := box23860_11_gram44_rightRows.map Grid.ofRows
private theorem box23860_11_gram44_right_eq : splitChild? row23860Orientation.signs box23860_11_gram44_run0 0 0 0 5 (185419257365096) true = box23860_11_gram44_right := by decide +kernel

private def box23860_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram44_left.bind (run row23860Orientation.signs 25 0x7385215360527532426065402130321073856052753265402130321073852153753264b0321073856052b051405121505310))).map Grid.toRows)
private def box23860_11_gram45_run0 : Option (Grid 12) := box23860_11_gram45_run0Rows.map Grid.ofRows
private theorem box23860_11_gram45_run0_eq : (box23860_11_gram44_left.bind (run row23860Orientation.signs 25 0x7385215360527532426065402130321073856052753265402130321073852153753264b0321073856052b051405121505310)) = box23860_11_gram45_run0 := by decide +kernel

private theorem box23860_11_gram45_run : box23860_11_gram44_left.bind (run row23860Orientation.signs 25 0x7385215360527532426065402130321073856052753265402130321073852153753264b0321073856052b051405121505310) = box23860_11_gram45_run0 :=
  box23860_11_gram45_run0_eq

private def box23860_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram45_run0 0 0 1 11 (124419100516100) false).map Grid.toRows)
private def box23860_11_gram45_left : Option (Grid 12) := box23860_11_gram45_leftRows.map Grid.ofRows
private theorem box23860_11_gram45_left_eq : splitChild? row23860Orientation.signs box23860_11_gram45_run0 0 0 1 11 (124419100516100) false = box23860_11_gram45_left := by decide +kernel

private def box23860_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram45_run0 0 0 1 11 (124419100516100) true).map Grid.toRows)
private def box23860_11_gram45_right : Option (Grid 12) := box23860_11_gram45_rightRows.map Grid.ofRows
private theorem box23860_11_gram45_right_eq : splitChild? row23860Orientation.signs box23860_11_gram45_run0 0 0 1 11 (124419100516100) true = box23860_11_gram45_right := by decide +kernel

private def box23860_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram45_left.bind (run row23860Orientation.signs 32 0x9740742074a994a797a497537532425121b09460426095407420321074a994a795b621b5738597a4975360527532b261425164b021b0b96094604260954065407420321095b621b57385705360527532b261b0614251405194b064b061b0b960654061b57385753254b1b05121303210))).map Grid.toRows)
private def box23860_11_gram46_run0 : Option (Grid 12) := box23860_11_gram46_run0Rows.map Grid.ofRows
private theorem box23860_11_gram46_run0_eq : (box23860_11_gram45_left.bind (run row23860Orientation.signs 32 0x9740742074a994a797a497537532425121b09460426095407420321074a994a795b621b5738597a4975360527532b261425164b021b0b96094604260954065407420321095b621b57385705360527532b261b0614251405194b064b061b0b960654061b57385753254b1b05121303210)) = box23860_11_gram46_run0 := by decide +kernel

private def box23860_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram46_run0.bind (run row23860Orientation.signs 24 0x9740742074a994a797a497537532425121b09460426095407420321074a994a795b621b5738597a4975360527532b261))).map Grid.toRows)
private def box23860_11_gram46_run32 : Option (Grid 12) := box23860_11_gram46_run32Rows.map Grid.ofRows
private theorem box23860_11_gram46_run32_eq : (box23860_11_gram46_run0.bind (run row23860Orientation.signs 24 0x9740742074a994a797a497537532425121b09460426095407420321074a994a795b621b5738597a4975360527532b261)) = box23860_11_gram46_run32 := by decide +kernel

private theorem box23860_11_gram46_run : box23860_11_gram45_left.bind (run row23860Orientation.signs 56 0x9740742074a994a797a497537532425121b09460426095407420321074a994a795b621b5738597a4975360527532b261425164b021b0b96094604260954065407420321095b621b57385705360527532b261b0614251405194b064b061b0b960654061b57385753254b1b05121303210) = box23860_11_gram46_run32 :=
  run_from_eq row23860Orientation.signs 32 24 0x9740742074a994a797a497537532425121b09460426095407420321074a994a795b621b5738597a4975360527532b261425164b021b0b96094604260954065407420321095b621b57385705360527532b261b0614251405194b064b061b0b960654061b57385753254b1b05121303210 box23860_11_gram46_run0_eq (box23860_11_gram46_run32_eq)

def box23860_11_gram46 : Tree 12 := .close 56 0x9740742074a994a797a497537532425121b09460426095407420321074a994a795b621b5738597a4975360527532b261425164b021b0b96094604260954065407420321095b621b57385705360527532b261b0614251405194b064b061b0b960654061b57385753254b1b05121303210
private theorem box23860_11_gram46_checked : box23860_11_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram46_run (by decide +kernel)

private def box23860_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram45_right.bind (run row23860Orientation.signs 13 0xb26121b06120b21021b5b26121b061b521b5b261b061b05161b0))).map Grid.toRows)
private def box23860_11_gram47_run0 : Option (Grid 12) := box23860_11_gram47_run0Rows.map Grid.ofRows
private theorem box23860_11_gram47_run0_eq : (box23860_11_gram45_right.bind (run row23860Orientation.signs 13 0xb26121b06120b21021b5b26121b061b521b5b261b061b05161b0)) = box23860_11_gram47_run0 := by decide +kernel

private theorem box23860_11_gram47_run : box23860_11_gram45_right.bind (run row23860Orientation.signs 13 0xb26121b06120b21021b5b26121b061b521b5b261b061b05161b0) = box23860_11_gram47_run0 :=
  box23860_11_gram47_run0_eq

def box23860_11_gram47 : Tree 12 := .close 13 0xb26121b06120b21021b5b26121b061b521b5b261b061b05161b0
private theorem box23860_11_gram47_checked : box23860_11_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box23860_11_gram47_run (by decide +kernel)

def box23860_11_gram45 : Tree 12 := .split 25 0x7385215360527532426065402130321073856052753265402130321073852153753264b0321073856052b051405121505310 1 11 (124419100516100) box23860_11_gram46 box23860_11_gram47
private theorem box23860_11_gram45_checked : box23860_11_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box23860_11_gram45_run box23860_11_gram45_left_eq box23860_11_gram45_right_eq box23860_11_gram46_checked box23860_11_gram47_checked

private def box23860_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram44_right.bind (run row23860Orientation.signs 4 0x3210738521505310))).map Grid.toRows)
private def box23860_11_gram48_run0 : Option (Grid 12) := box23860_11_gram48_run0Rows.map Grid.ofRows
private theorem box23860_11_gram48_run0_eq : (box23860_11_gram44_right.bind (run row23860Orientation.signs 4 0x3210738521505310)) = box23860_11_gram48_run0 := by decide +kernel

private theorem box23860_11_gram48_run : box23860_11_gram44_right.bind (run row23860Orientation.signs 4 0x3210738521505310) = box23860_11_gram48_run0 :=
  box23860_11_gram48_run0_eq

private def box23860_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram48_run0 0 0 1 11 (124419100516100) false).map Grid.toRows)
private def box23860_11_gram48_left : Option (Grid 12) := box23860_11_gram48_leftRows.map Grid.ofRows
private theorem box23860_11_gram48_left_eq : splitChild? row23860Orientation.signs box23860_11_gram48_run0 0 0 1 11 (124419100516100) false = box23860_11_gram48_left := by decide +kernel

private def box23860_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram48_run0 0 0 1 11 (124419100516100) true).map Grid.toRows)
private def box23860_11_gram48_right : Option (Grid 12) := box23860_11_gram48_rightRows.map Grid.ofRows
private theorem box23860_11_gram48_right_eq : splitChild? row23860Orientation.signs box23860_11_gram48_run0 0 0 1 11 (124419100516100) true = box23860_11_gram48_right := by decide +kernel

private def box23860_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram48_left.bind (run row23860Orientation.signs 12 0xa243a394ba6494b064b0425343514051a541b96054b1b051))).map Grid.toRows)
private def box23860_11_gram49_run0 : Option (Grid 12) := box23860_11_gram49_run0Rows.map Grid.ofRows
private theorem box23860_11_gram49_run0_eq : (box23860_11_gram48_left.bind (run row23860Orientation.signs 12 0xa243a394ba6494b064b0425343514051a541b96054b1b051)) = box23860_11_gram49_run0 := by decide +kernel

private theorem box23860_11_gram49_run : box23860_11_gram48_left.bind (run row23860Orientation.signs 12 0xa243a394ba6494b064b0425343514051a541b96054b1b051) = box23860_11_gram49_run0 :=
  box23860_11_gram49_run0_eq

private def box23860_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram49_run0 0 0 0 5 (195711877972603) false).map Grid.toRows)
private def box23860_11_gram49_left : Option (Grid 12) := box23860_11_gram49_leftRows.map Grid.ofRows
private theorem box23860_11_gram49_left_eq : splitChild? row23860Orientation.signs box23860_11_gram49_run0 0 0 0 5 (195711877972603) false = box23860_11_gram49_left := by decide +kernel

private def box23860_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram49_run0 0 0 0 5 (195711877972603) true).map Grid.toRows)
private def box23860_11_gram49_right : Option (Grid 12) := box23860_11_gram49_rightRows.map Grid.ofRows
private theorem box23860_11_gram49_right_eq : splitChild? row23860Orientation.signs box23860_11_gram49_run0 0 0 0 5 (195711877972603) true = box23860_11_gram49_right := by decide +kernel

private def box23860_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram49_left.bind (run row23860Orientation.signs 21 0x43a9a375a543a532a3b97385a394a543a24394b0b960ba40a07260527032b3514351b051405132505310))).map Grid.toRows)
private def box23860_11_gram50_run0 : Option (Grid 12) := box23860_11_gram50_run0Rows.map Grid.ofRows
private theorem box23860_11_gram50_run0_eq : (box23860_11_gram49_left.bind (run row23860Orientation.signs 21 0x43a9a375a543a532a3b97385a394a543a24394b0b960ba40a07260527032b3514351b051405132505310)) = box23860_11_gram50_run0 := by decide +kernel

private theorem box23860_11_gram50_run : box23860_11_gram49_left.bind (run row23860Orientation.signs 21 0x43a9a375a543a532a3b97385a394a543a24394b0b960ba40a07260527032b3514351b051405132505310) = box23860_11_gram50_run0 :=
  box23860_11_gram50_run0_eq

def box23860_11_gram50 : Tree 12 := .close 21 0x43a9a375a543a532a3b97385a394a543a24394b0b960ba40a07260527032b3514351b051405132505310
private theorem box23860_11_gram50_checked : box23860_11_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram50_run (by decide +kernel)

private def box23860_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram49_right.bind (run row23860Orientation.signs 32 0xa398a38798a573a5a895a87598b3a5439543a5329541b9a094a0ba40a34091303210a3b9a0b990a4a394a07294b091b0b960ba40a0542153a543a243a072703232107385a39442532153a243b3514351b051325021505310))).map Grid.toRows)
private def box23860_11_gram51_run0 : Option (Grid 12) := box23860_11_gram51_run0Rows.map Grid.ofRows
private theorem box23860_11_gram51_run0_eq : (box23860_11_gram49_right.bind (run row23860Orientation.signs 32 0xa398a38798a573a5a895a87598b3a5439543a5329541b9a094a0ba40a34091303210a3b9a0b990a4a394a07294b091b0b960ba40a0542153a543a243a072703232107385a39442532153a243b3514351b051325021505310)) = box23860_11_gram51_run0 := by decide +kernel

private def box23860_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram51_run0.bind (run row23860Orientation.signs 12 0xa398a38798a573a5a895a87598b3a5439543a5329541b9a0))).map Grid.toRows)
private def box23860_11_gram51_run32 : Option (Grid 12) := box23860_11_gram51_run32Rows.map Grid.ofRows
private theorem box23860_11_gram51_run32_eq : (box23860_11_gram51_run0.bind (run row23860Orientation.signs 12 0xa398a38798a573a5a895a87598b3a5439543a5329541b9a0)) = box23860_11_gram51_run32 := by decide +kernel

private theorem box23860_11_gram51_run : box23860_11_gram49_right.bind (run row23860Orientation.signs 44 0xa398a38798a573a5a895a87598b3a5439543a5329541b9a094a0ba40a34091303210a3b9a0b990a4a394a07294b091b0b960ba40a0542153a543a243a072703232107385a39442532153a243b3514351b051325021505310) = box23860_11_gram51_run32 :=
  run_from_eq row23860Orientation.signs 32 12 0xa398a38798a573a5a895a87598b3a5439543a5329541b9a094a0ba40a34091303210a3b9a0b990a4a394a07294b091b0b960ba40a0542153a543a243a072703232107385a39442532153a243b3514351b051325021505310 box23860_11_gram51_run0_eq (box23860_11_gram51_run32_eq)

def box23860_11_gram51 : Tree 12 := .close 44 0xa398a38798a573a5a895a87598b3a5439543a5329541b9a094a0ba40a34091303210a3b9a0b990a4a394a07294b091b0b960ba40a0542153a543a243a072703232107385a39442532153a243b3514351b051325021505310
private theorem box23860_11_gram51_checked : box23860_11_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box23860_11_gram51_run (by decide +kernel)

def box23860_11_gram49 : Tree 12 := .split 12 0xa243a394ba6494b064b0425343514051a541b96054b1b051 0 5 (195711877972603) box23860_11_gram50 box23860_11_gram51
private theorem box23860_11_gram49_checked : box23860_11_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box23860_11_gram49_run box23860_11_gram49_left_eq box23860_11_gram49_right_eq box23860_11_gram50_checked box23860_11_gram51_checked

private def box23860_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram48_right.bind (run row23860Orientation.signs 32 0xa1b4a072a2b1ba4021b5a1b4a0727032a2b1b261ba40321021b5a1b42153a072a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba4032102153a243a072321021b542532153a2437032b2614260321021b5a394ba6442532153b261a04194b064b043514051b960321061b521b5a1b4b25354b1b261b351b251b051))).map Grid.toRows)
private def box23860_11_gram52_run0 : Option (Grid 12) := box23860_11_gram52_run0Rows.map Grid.ofRows
private theorem box23860_11_gram52_run0_eq : (box23860_11_gram48_right.bind (run row23860Orientation.signs 32 0xa1b4a072a2b1ba4021b5a1b4a0727032a2b1b261ba40321021b5a1b42153a072a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba4032102153a243a072321021b542532153a2437032b2614260321021b5a394ba6442532153b261a04194b064b043514051b960321061b521b5a1b4b25354b1b261b351b251b051)) = box23860_11_gram52_run0 := by decide +kernel

private def box23860_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram52_run0.bind (run row23860Orientation.signs 32 0xa1b4a072a2b1ba4021b5a1b4a0727032a2b1b261ba40321021b5a1b42153a072a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba4032102153a243))).map Grid.toRows)
private def box23860_11_gram52_run32 : Option (Grid 12) := box23860_11_gram52_run32Rows.map Grid.ofRows
private theorem box23860_11_gram52_run32_eq : (box23860_11_gram52_run0.bind (run row23860Orientation.signs 32 0xa1b4a072a2b1ba4021b5a1b4a0727032a2b1b261ba40321021b5a1b42153a072a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba4032102153a243)) = box23860_11_gram52_run32 := by decide +kernel

private def box23860_11_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram52_run32.bind (run row23860Orientation.signs 25 0xa1b4a072a2b1ba4021b5a1b4a0727032a2b1b261ba40321021b5a1b42153a072a2b1b261ba40321021b5a1b42153a0727032))).map Grid.toRows)
private def box23860_11_gram52_run64 : Option (Grid 12) := box23860_11_gram52_run64Rows.map Grid.ofRows
private theorem box23860_11_gram52_run64_eq : (box23860_11_gram52_run32.bind (run row23860Orientation.signs 25 0xa1b4a072a2b1ba4021b5a1b4a0727032a2b1b261ba40321021b5a1b42153a072a2b1b261ba40321021b5a1b42153a0727032)) = box23860_11_gram52_run64 := by decide +kernel

private theorem box23860_11_gram52_run : box23860_11_gram48_right.bind (run row23860Orientation.signs 89 0xa1b4a072a2b1ba4021b5a1b4a0727032a2b1b261ba40321021b5a1b42153a072a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba4032102153a243a072321021b542532153a2437032b2614260321021b5a394ba6442532153b261a04194b064b043514051b960321061b521b5a1b4b25354b1b261b351b251b051) = box23860_11_gram52_run64 :=
  run_from_eq row23860Orientation.signs 32 57 0xa1b4a072a2b1ba4021b5a1b4a0727032a2b1b261ba40321021b5a1b42153a072a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba4032102153a243a072321021b542532153a2437032b2614260321021b5a394ba6442532153b261a04194b064b043514051b960321061b521b5a1b4b25354b1b261b351b251b051 box23860_11_gram52_run0_eq (run_from_eq row23860Orientation.signs 32 25 0xa1b4a072a2b1ba4021b5a1b4a0727032a2b1b261ba40321021b5a1b42153a072a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba4032102153a243 box23860_11_gram52_run32_eq (box23860_11_gram52_run64_eq))

private def box23860_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram52_run64 0 0 0 5 (195711877972603) false).map Grid.toRows)
private def box23860_11_gram52_left : Option (Grid 12) := box23860_11_gram52_leftRows.map Grid.ofRows
private theorem box23860_11_gram52_left_eq : splitChild? row23860Orientation.signs box23860_11_gram52_run64 0 0 0 5 (195711877972603) false = box23860_11_gram52_left := by decide +kernel

private def box23860_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram52_run64 0 0 0 5 (195711877972603) true).map Grid.toRows)
private def box23860_11_gram52_right : Option (Grid 12) := box23860_11_gram52_rightRows.map Grid.ofRows
private theorem box23860_11_gram52_right_eq : splitChild? row23860Orientation.signs box23860_11_gram52_run64 0 0 0 5 (195711877972603) true = box23860_11_gram52_right := by decide +kernel

private def box23860_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram52_left.bind (run row23860Orientation.signs 32 0xa064a054a693a543a372a07263526052a532a6b064b0a2b0ba40a54065403210a3b9a0b921b57385b253a0b2a0726052a2b1b261b351b251b0512150ba405310))).map Grid.toRows)
private def box23860_11_gram53_run0 : Option (Grid 12) := box23860_11_gram53_run0Rows.map Grid.ofRows
private theorem box23860_11_gram53_run0_eq : (box23860_11_gram52_left.bind (run row23860Orientation.signs 32 0xa064a054a693a543a372a07263526052a532a6b064b0a2b0ba40a54065403210a3b9a0b921b57385b253a0b2a0726052a2b1b261b351b251b0512150ba405310)) = box23860_11_gram53_run0 := by decide +kernel

private theorem box23860_11_gram53_run : box23860_11_gram52_left.bind (run row23860Orientation.signs 32 0xa064a054a693a543a372a07263526052a532a6b064b0a2b0ba40a54065403210a3b9a0b921b57385b253a0b2a0726052a2b1b261b351b251b0512150ba405310) = box23860_11_gram53_run0 :=
  box23860_11_gram53_run0_eq

def box23860_11_gram53 : Tree 12 := .close 32 0xa064a054a693a543a372a07263526052a532a6b064b0a2b0ba40a54065403210a3b9a0b921b57385b253a0b2a0726052a2b1b261b351b251b0512150ba405310
private theorem box23860_11_gram53_checked : box23860_11_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram53_run (by decide +kernel)

private def box23860_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram52_right.bind (run row23860Orientation.signs 32 0x5397957697a576a575a3a543954365b276a2a3729562a532b261a6b0a2b092b094a0a690ba40a3403210a3b9a0b97385b2532153a543a072a2b1b3514351b05140512150ba405310))).map Grid.toRows)
private def box23860_11_gram54_run0 : Option (Grid 12) := box23860_11_gram54_run0Rows.map Grid.ofRows
private theorem box23860_11_gram54_run0_eq : (box23860_11_gram52_right.bind (run row23860Orientation.signs 32 0x5397957697a576a575a3a543954365b276a2a3729562a532b261a6b0a2b092b094a0a690ba40a3403210a3b9a0b97385b2532153a543a072a2b1b3514351b05140512150ba405310)) = box23860_11_gram54_run0 := by decide +kernel

private def box23860_11_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram54_run0.bind (run row23860Orientation.signs 4 0x5397957697a576a5))).map Grid.toRows)
private def box23860_11_gram54_run32 : Option (Grid 12) := box23860_11_gram54_run32Rows.map Grid.ofRows
private theorem box23860_11_gram54_run32_eq : (box23860_11_gram54_run0.bind (run row23860Orientation.signs 4 0x5397957697a576a5)) = box23860_11_gram54_run32 := by decide +kernel

private theorem box23860_11_gram54_run : box23860_11_gram52_right.bind (run row23860Orientation.signs 36 0x5397957697a576a575a3a543954365b276a2a3729562a532b261a6b0a2b092b094a0a690ba40a3403210a3b9a0b97385b2532153a543a072a2b1b3514351b05140512150ba405310) = box23860_11_gram54_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0x5397957697a576a575a3a543954365b276a2a3729562a532b261a6b0a2b092b094a0a690ba40a3403210a3b9a0b97385b2532153a543a072a2b1b3514351b05140512150ba405310 box23860_11_gram54_run0_eq (box23860_11_gram54_run32_eq)

def box23860_11_gram54 : Tree 12 := .close 36 0x5397957697a576a575a3a543954365b276a2a3729562a532b261a6b0a2b092b094a0a690ba40a3403210a3b9a0b97385b2532153a543a072a2b1b3514351b05140512150ba405310
private theorem box23860_11_gram54_checked : box23860_11_gram54.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box23860_11_gram54_run (by decide +kernel)

def box23860_11_gram52 : Tree 12 := .split 89 0xa1b4a072a2b1ba4021b5a1b4a0727032a2b1b261ba40321021b5a1b42153a072a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba4032102153a243a072321021b542532153a2437032b2614260321021b5a394ba6442532153b261a04194b064b043514051b960321061b521b5a1b4b25354b1b261b351b251b051 0 5 (195711877972603) box23860_11_gram53 box23860_11_gram54
private theorem box23860_11_gram52_checked : box23860_11_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram52_run box23860_11_gram52_left_eq box23860_11_gram52_right_eq box23860_11_gram53_checked box23860_11_gram54_checked

def box23860_11_gram48 : Tree 12 := .split 4 0x3210738521505310 1 11 (124419100516100) box23860_11_gram49 box23860_11_gram52
private theorem box23860_11_gram48_checked : box23860_11_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram48_run box23860_11_gram48_left_eq box23860_11_gram48_right_eq box23860_11_gram49_checked box23860_11_gram52_checked

def box23860_11_gram44 : Tree 12 := .split 3 0x61b5654054b1 0 5 (185419257365096) box23860_11_gram45 box23860_11_gram48
private theorem box23860_11_gram44_checked : box23860_11_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box23860_11_gram44_run box23860_11_gram44_left_eq box23860_11_gram44_right_eq box23860_11_gram45_checked box23860_11_gram48_checked

private def box23860_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram43_right.bind (run row23860Orientation.signs 9 0x21b5b26161b5435142516540a1b454b143b1))).map Grid.toRows)
private def box23860_11_gram55_run0 : Option (Grid 12) := box23860_11_gram55_run0Rows.map Grid.ofRows
private theorem box23860_11_gram55_run0_eq : (box23860_11_gram43_right.bind (run row23860Orientation.signs 9 0x21b5b26161b5435142516540a1b454b143b1)) = box23860_11_gram55_run0 := by decide +kernel

private theorem box23860_11_gram55_run : box23860_11_gram43_right.bind (run row23860Orientation.signs 9 0x21b5b26161b5435142516540a1b454b143b1) = box23860_11_gram55_run0 :=
  box23860_11_gram55_run0_eq

private def box23860_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram55_run0 0 0 0 5 (185419257365096) false).map Grid.toRows)
private def box23860_11_gram55_left : Option (Grid 12) := box23860_11_gram55_leftRows.map Grid.ofRows
private theorem box23860_11_gram55_left_eq : splitChild? row23860Orientation.signs box23860_11_gram55_run0 0 0 0 5 (185419257365096) false = box23860_11_gram55_left := by decide +kernel

private def box23860_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram55_run0 0 0 0 5 (185419257365096) true).map Grid.toRows)
private def box23860_11_gram55_right : Option (Grid 12) := box23860_11_gram55_rightRows.map Grid.ofRows
private theorem box23860_11_gram55_right_eq : splitChild? row23860Orientation.signs box23860_11_gram55_run0 0 0 0 5 (185419257365096) true = box23860_11_gram55_right := by decide +kernel

private def box23860_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram55_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310))).map Grid.toRows)
private def box23860_11_gram56_run0 : Option (Grid 12) := box23860_11_gram56_run0Rows.map Grid.ofRows
private theorem box23860_11_gram56_run0_eq : (box23860_11_gram55_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310)) = box23860_11_gram56_run0 := by decide +kernel

private theorem box23860_11_gram56_run : box23860_11_gram55_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310) = box23860_11_gram56_run0 :=
  box23860_11_gram56_run0_eq

def box23860_11_gram56 : Tree 12 := .close 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310
private theorem box23860_11_gram56_checked : box23860_11_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram56_run (by decide +kernel)

private def box23860_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram55_right.bind (run row23860Orientation.signs 28 0x21b52153a243a372b261423143214260321021b521536052b261321061b521b5215365b2b261a04132107385b2532153b351405153103210))).map Grid.toRows)
private def box23860_11_gram57_run0 : Option (Grid 12) := box23860_11_gram57_run0Rows.map Grid.ofRows
private theorem box23860_11_gram57_run0_eq : (box23860_11_gram55_right.bind (run row23860Orientation.signs 28 0x21b52153a243a372b261423143214260321021b521536052b261321061b521b5215365b2b261a04132107385b2532153b351405153103210)) = box23860_11_gram57_run0 := by decide +kernel

private theorem box23860_11_gram57_run : box23860_11_gram55_right.bind (run row23860Orientation.signs 28 0x21b52153a243a372b261423143214260321021b521536052b261321061b521b5215365b2b261a04132107385b2532153b351405153103210) = box23860_11_gram57_run0 :=
  box23860_11_gram57_run0_eq

private def box23860_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram57_run0 0 0 1 11 (147729214248674) false).map Grid.toRows)
private def box23860_11_gram57_left : Option (Grid 12) := box23860_11_gram57_leftRows.map Grid.ofRows
private theorem box23860_11_gram57_left_eq : splitChild? row23860Orientation.signs box23860_11_gram57_run0 0 0 1 11 (147729214248674) false = box23860_11_gram57_left := by decide +kernel

private def box23860_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_11_gram57_run0 0 0 1 11 (147729214248674) true).map Grid.toRows)
private def box23860_11_gram57_right : Option (Grid 12) := box23860_11_gram57_rightRows.map Grid.ofRows
private theorem box23860_11_gram57_right_eq : splitChild? row23860Orientation.signs box23860_11_gram57_run0 0 0 1 11 (147729214248674) true = box23860_11_gram57_right := by decide +kernel

private def box23860_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram57_left.bind (run row23860Orientation.signs 32 0x64326341423143a9a342a2b14231432194b04260ba40321021b5ba64a0727032b2614351405164b0b960321061b521b52153a243a37254b142b1b261b05143213210))).map Grid.toRows)
private def box23860_11_gram58_run0 : Option (Grid 12) := box23860_11_gram58_run0Rows.map Grid.ofRows
private theorem box23860_11_gram58_run0_eq : (box23860_11_gram57_left.bind (run row23860Orientation.signs 32 0x64326341423143a9a342a2b14231432194b04260ba40321021b5ba64a0727032b2614351405164b0b960321061b521b52153a243a37254b142b1b261b05143213210)) = box23860_11_gram58_run0 := by decide +kernel

private def box23860_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram58_run0.bind (run row23860Orientation.signs 1 0x6432))).map Grid.toRows)
private def box23860_11_gram58_run32 : Option (Grid 12) := box23860_11_gram58_run32Rows.map Grid.ofRows
private theorem box23860_11_gram58_run32_eq : (box23860_11_gram58_run0.bind (run row23860Orientation.signs 1 0x6432)) = box23860_11_gram58_run32 := by decide +kernel

private theorem box23860_11_gram58_run : box23860_11_gram57_left.bind (run row23860Orientation.signs 33 0x64326341423143a9a342a2b14231432194b04260ba40321021b5ba64a0727032b2614351405164b0b960321061b521b52153a243a37254b142b1b261b05143213210) = box23860_11_gram58_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x64326341423143a9a342a2b14231432194b04260ba40321021b5ba64a0727032b2614351405164b0b960321061b521b52153a243a37254b142b1b261b05143213210 box23860_11_gram58_run0_eq (box23860_11_gram58_run32_eq)

def box23860_11_gram58 : Tree 12 := .close 33 0x64326341423143a9a342a2b14231432194b04260ba40321021b5ba64a0727032b2614351405164b0b960321061b521b52153a243a37254b142b1b261b05143213210
private theorem box23860_11_gram58_checked : box23860_11_gram58.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box23860_11_gram58_run (by decide +kernel)

private def box23860_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram57_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051))).map Grid.toRows)
private def box23860_11_gram59_run0 : Option (Grid 12) := box23860_11_gram59_run0Rows.map Grid.ofRows
private theorem box23860_11_gram59_run0_eq : (box23860_11_gram57_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051)) = box23860_11_gram59_run0 := by decide +kernel

private theorem box23860_11_gram59_run : box23860_11_gram57_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051) = box23860_11_gram59_run0 :=
  box23860_11_gram59_run0_eq

def box23860_11_gram59 : Tree 12 := .close 11 0xb532b2613251b32121b0612021b5b253b261b351b051
private theorem box23860_11_gram59_checked : box23860_11_gram59.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box23860_11_gram59_run (by decide +kernel)

def box23860_11_gram57 : Tree 12 := .split 28 0x21b52153a243a372b261423143214260321021b521536052b261321061b521b5215365b2b261a04132107385b2532153b351405153103210 1 11 (147729214248674) box23860_11_gram58 box23860_11_gram59
private theorem box23860_11_gram57_checked : box23860_11_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram57_run box23860_11_gram57_left_eq box23860_11_gram57_right_eq box23860_11_gram58_checked box23860_11_gram59_checked

def box23860_11_gram55 : Tree 12 := .split 9 0x21b5b26161b5435142516540a1b454b143b1 0 5 (185419257365096) box23860_11_gram56 box23860_11_gram57
private theorem box23860_11_gram55_checked : box23860_11_gram55.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram55_run box23860_11_gram55_left_eq box23860_11_gram55_right_eq box23860_11_gram56_checked box23860_11_gram57_checked

def box23860_11_gram43 : Tree 12 := .split 0 0x0 1 11 (136074157382387) box23860_11_gram44 box23860_11_gram55
private theorem box23860_11_gram43_checked : box23860_11_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram43_run box23860_11_gram43_left_eq box23860_11_gram43_right_eq box23860_11_gram44_checked box23860_11_gram55_checked

def box23860_11_gram41 : Tree 12 := .split 1 0x54b1 0 5 (164834016150082) box23860_11_gram42 box23860_11_gram43
private theorem box23860_11_gram41_checked : box23860_11_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box23860_11_gram41_run box23860_11_gram41_left_eq box23860_11_gram41_right_eq box23860_11_gram42_checked box23860_11_gram43_checked

private def box23860_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram40_right.bind (run row23860Orientation.signs 32 0x10b3b352b261532121b0b1206120321061b521b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_11_gram60_run0 : Option (Grid 12) := box23860_11_gram60_run0Rows.map Grid.ofRows
private theorem box23860_11_gram60_run0_eq : (box23860_11_gram40_right.bind (run row23860Orientation.signs 32 0x10b3b352b261532121b0b1206120321061b521b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051)) = box23860_11_gram60_run0 := by decide +kernel

private def box23860_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_11_gram60_run0.bind (run row23860Orientation.signs 2 0x10b3b352))).map Grid.toRows)
private def box23860_11_gram60_run32 : Option (Grid 12) := box23860_11_gram60_run32Rows.map Grid.ofRows
private theorem box23860_11_gram60_run32_eq : (box23860_11_gram60_run0.bind (run row23860Orientation.signs 2 0x10b3b352)) = box23860_11_gram60_run32 := by decide +kernel

private theorem box23860_11_gram60_run : box23860_11_gram40_right.bind (run row23860Orientation.signs 34 0x10b3b352b261532121b0b1206120321061b521b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051) = box23860_11_gram60_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x10b3b352b261532121b0b1206120321061b521b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051 box23860_11_gram60_run0_eq (box23860_11_gram60_run32_eq)

def box23860_11_gram60 : Tree 12 := .close 34 0x10b3b352b261532121b0b1206120321061b521b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051
private theorem box23860_11_gram60_checked : box23860_11_gram60.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box23860_11_gram60_run (by decide +kernel)

def box23860_11_gram40 : Tree 12 := .split 14 0x32102153213032102153502121303210215321303210215321303210 1 11 (159384271114961) box23860_11_gram41 box23860_11_gram60
theorem box23860_11_gram40_checked : box23860_11_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_11_gram40_run box23860_11_gram40_left_eq box23860_11_gram40_right_eq box23860_11_gram41_checked box23860_11_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

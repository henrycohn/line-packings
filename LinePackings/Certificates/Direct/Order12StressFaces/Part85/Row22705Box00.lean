module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22705 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22705_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22705Pattern row22705Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box22705_0_start : Option (Grid 12) := box22705_0_startRows.map Grid.ofRows
private theorem box22705_0_start_eq : (some (angleStart row22705Pattern row22705Cuts (203787883138514, 205265626766245))) = box22705_0_start := by decide +kernel

private def box22705_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_0_start.bind (run row22705Orientation.signs 32 0x2153b960b9402130321076b4b064b08321538051649021303210b3a5b175b58350832153805121303210b3a55083b57321538051502121303210b1877385215321303210))).map Grid.toRows)
private def box22705_0_gram0_run0 : Option (Grid 12) := box22705_0_gram0_run0Rows.map Grid.ofRows
private theorem box22705_0_gram0_run0_eq : (box22705_0_start.bind (run row22705Orientation.signs 32 0x2153b960b9402130321076b4b064b08321538051649021303210b3a5b175b58350832153805121303210b3a55083b57321538051502121303210b1877385215321303210)) = box22705_0_gram0_run0 := by decide +kernel

private def box22705_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_0_gram0_run0.bind (run row22705Orientation.signs 2 0x2153b960))).map Grid.toRows)
private def box22705_0_gram0_run32 : Option (Grid 12) := box22705_0_gram0_run32Rows.map Grid.ofRows
private theorem box22705_0_gram0_run32_eq : (box22705_0_gram0_run0.bind (run row22705Orientation.signs 2 0x2153b960)) = box22705_0_gram0_run32 := by decide +kernel

private theorem box22705_0_gram0_run : box22705_0_start.bind (run row22705Orientation.signs 34 0x2153b960b9402130321076b4b064b08321538051649021303210b3a5b175b58350832153805121303210b3a55083b57321538051502121303210b1877385215321303210) = box22705_0_gram0_run32 :=
  run_from_eq row22705Orientation.signs 32 2 0x2153b960b9402130321076b4b064b08321538051649021303210b3a5b175b58350832153805121303210b3a55083b57321538051502121303210b1877385215321303210 box22705_0_gram0_run0_eq (box22705_0_gram0_run32_eq)

private def box22705_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_0_gram0_run32 0 0 4 8 (-120796420676990) false).map Grid.toRows)
private def box22705_0_gram0_left : Option (Grid 12) := box22705_0_gram0_leftRows.map Grid.ofRows
private theorem box22705_0_gram0_left_eq : splitChild? row22705Orientation.signs box22705_0_gram0_run32 0 0 4 8 (-120796420676990) false = box22705_0_gram0_left := by decide +kernel

private def box22705_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_0_gram0_run32 0 0 4 8 (-120796420676990) true).map Grid.toRows)
private def box22705_0_gram0_right : Option (Grid 12) := box22705_0_gram0_rightRows.map Grid.ofRows
private theorem box22705_0_gram0_right_eq : splitChild? row22705Orientation.signs box22705_0_gram0_run32 0 0 4 8 (-120796420676990) true = box22705_0_gram0_right := by decide +kernel

private def box22705_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_0_gram0_left.bind (run row22705Orientation.signs 32 0xa874a7838473a743a3b273b243b24321b2402130321084baa3b821b7428740b671b4a784b264b083a253b3a2b17264b084906490b460b1302130321082ba80b990b842b721b760b4b264b064b083a25364b06490b960b460b9409840b340b1302130321080b942b760b4b264b083b340213032104287b296987492a3a2532153438182713210))).map Grid.toRows)
private def box22705_0_gram1_run0 : Option (Grid 12) := box22705_0_gram1_run0Rows.map Grid.ofRows
private theorem box22705_0_gram1_run0_eq : (box22705_0_gram0_left.bind (run row22705Orientation.signs 32 0xa874a7838473a743a3b273b243b24321b2402130321084baa3b821b7428740b671b4a784b264b083a253b3a2b17264b084906490b460b1302130321082ba80b990b842b721b760b4b264b064b083a25364b06490b960b460b9409840b340b1302130321080b942b760b4b264b083b340213032104287b296987492a3a2532153438182713210)) = box22705_0_gram1_run0 := by decide +kernel

private def box22705_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_0_gram1_run0.bind (run row22705Orientation.signs 32 0xa874a7838473a743a3b273b243b24321b2402130321084baa3b821b7428740b671b4a784b264b083a253b3a2b17264b084906490b460b1302130321082ba80b990b842b721b7))).map Grid.toRows)
private def box22705_0_gram1_run32 : Option (Grid 12) := box22705_0_gram1_run32Rows.map Grid.ofRows
private theorem box22705_0_gram1_run32_eq : (box22705_0_gram1_run0.bind (run row22705Orientation.signs 32 0xa874a7838473a743a3b273b243b24321b2402130321084baa3b821b7428740b671b4a784b264b083a253b3a2b17264b084906490b460b1302130321082ba80b990b842b721b7)) = box22705_0_gram1_run32 := by decide +kernel

private def box22705_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_0_gram1_run32.bind (run row22705Orientation.signs 3 0xa874a7838473))).map Grid.toRows)
private def box22705_0_gram1_run64 : Option (Grid 12) := box22705_0_gram1_run64Rows.map Grid.ofRows
private theorem box22705_0_gram1_run64_eq : (box22705_0_gram1_run32.bind (run row22705Orientation.signs 3 0xa874a7838473)) = box22705_0_gram1_run64 := by decide +kernel

private theorem box22705_0_gram1_run : box22705_0_gram0_left.bind (run row22705Orientation.signs 67 0xa874a7838473a743a3b273b243b24321b2402130321084baa3b821b7428740b671b4a784b264b083a253b3a2b17264b084906490b460b1302130321082ba80b990b842b721b760b4b264b064b083a25364b06490b960b460b9409840b340b1302130321080b942b760b4b264b083b340213032104287b296987492a3a2532153438182713210) = box22705_0_gram1_run64 :=
  run_from_eq row22705Orientation.signs 32 35 0xa874a7838473a743a3b273b243b24321b2402130321084baa3b821b7428740b671b4a784b264b083a253b3a2b17264b084906490b460b1302130321082ba80b990b842b721b760b4b264b064b083a25364b06490b960b460b9409840b340b1302130321080b942b760b4b264b083b340213032104287b296987492a3a2532153438182713210 box22705_0_gram1_run0_eq (run_from_eq row22705Orientation.signs 32 3 0xa874a7838473a743a3b273b243b24321b2402130321084baa3b821b7428740b671b4a784b264b083a253b3a2b17264b084906490b460b1302130321082ba80b990b842b721b7 box22705_0_gram1_run32_eq (box22705_0_gram1_run64_eq))

def box22705_0_gram1 : Tree 12 := .close 67 0xa874a7838473a743a3b273b243b24321b2402130321084baa3b821b7428740b671b4a784b264b083a253b3a2b17264b084906490b460b1302130321082ba80b990b842b721b760b4b264b064b083a25364b06490b960b460b9409840b340b1302130321080b942b760b4b264b083b340213032104287b296987492a3a2532153438182713210
private theorem box22705_0_gram1_checked : box22705_0_gram1.checkToFrom row22705Orientation.signs (fun _ => false) box22705_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box22705_0_gram1_run (by decide +kernel)

private def box22705_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_0_gram0_right.bind (run row22705Orientation.signs 15 0xb29692a343a221303210a253215321303210215321303210867421303210))).map Grid.toRows)
private def box22705_0_gram2_run0 : Option (Grid 12) := box22705_0_gram2_run0Rows.map Grid.ofRows
private theorem box22705_0_gram2_run0_eq : (box22705_0_gram0_right.bind (run row22705Orientation.signs 15 0xb29692a343a221303210a253215321303210215321303210867421303210)) = box22705_0_gram2_run0 := by decide +kernel

private theorem box22705_0_gram2_run : box22705_0_gram0_right.bind (run row22705Orientation.signs 15 0xb29692a343a221303210a253215321303210215321303210867421303210) = box22705_0_gram2_run0 :=
  box22705_0_gram2_run0_eq

private def box22705_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_0_gram2_run0 0 0 3 4 (114734634508046) false).map Grid.toRows)
private def box22705_0_gram2_left : Option (Grid 12) := box22705_0_gram2_leftRows.map Grid.ofRows
private theorem box22705_0_gram2_left_eq : splitChild? row22705Orientation.signs box22705_0_gram2_run0 0 0 3 4 (114734634508046) false = box22705_0_gram2_left := by decide +kernel

private def box22705_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_0_gram2_run0 0 0 3 4 (114734634508046) true).map Grid.toRows)
private def box22705_0_gram2_right : Option (Grid 12) := box22705_0_gram2_rightRows.map Grid.ofRows
private theorem box22705_0_gram2_right_eq : splitChild? row22705Orientation.signs box22705_0_gram2_run0 0 0 3 4 (114734634508046) true = box22705_0_gram2_right := by decide +kernel

private def box22705_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_0_gram2_left.bind (run row22705Orientation.signs 11 0x54838543548143b084ba84b7548686b4b460b083b340))).map Grid.toRows)
private def box22705_0_gram3_run0 : Option (Grid 12) := box22705_0_gram3_run0Rows.map Grid.ofRows
private theorem box22705_0_gram3_run0_eq : (box22705_0_gram2_left.bind (run row22705Orientation.signs 11 0x54838543548143b084ba84b7548686b4b460b083b340)) = box22705_0_gram3_run0 := by decide +kernel

private theorem box22705_0_gram3_run : box22705_0_gram2_left.bind (run row22705Orientation.signs 11 0x54838543548143b084ba84b7548686b4b460b083b340) = box22705_0_gram3_run0 :=
  box22705_0_gram3_run0_eq

def box22705_0_gram3 : Tree 12 := .close 11 0x54838543548143b084ba84b7548686b4b460b083b340
private theorem box22705_0_gram3_checked : box22705_0_gram3.checkToFrom row22705Orientation.signs (fun _ => false) box22705_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box22705_0_gram3_run (by decide +kernel)

private def box22705_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_0_gram2_right.bind (run row22705Orientation.signs 32 0x70b676b470b460b4b064b08370b2b3a2b472b742764260424231403164b06490b460b2402130321042b721b760b4b264b064b083b3a243a2423140316490b13042b760b4b264b06442a343a242314031))).map Grid.toRows)
private def box22705_0_gram4_run0 : Option (Grid 12) := box22705_0_gram4_run0Rows.map Grid.ofRows
private theorem box22705_0_gram4_run0_eq : (box22705_0_gram2_right.bind (run row22705Orientation.signs 32 0x70b676b470b460b4b064b08370b2b3a2b472b742764260424231403164b06490b460b2402130321042b721b760b4b264b064b083b3a243a2423140316490b13042b760b4b264b06442a343a242314031)) = box22705_0_gram4_run0 := by decide +kernel

private def box22705_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_0_gram4_run0.bind (run row22705Orientation.signs 8 0x70b676b470b460b4b064b08370b2b3a2))).map Grid.toRows)
private def box22705_0_gram4_run32 : Option (Grid 12) := box22705_0_gram4_run32Rows.map Grid.ofRows
private theorem box22705_0_gram4_run32_eq : (box22705_0_gram4_run0.bind (run row22705Orientation.signs 8 0x70b676b470b460b4b064b08370b2b3a2)) = box22705_0_gram4_run32 := by decide +kernel

private theorem box22705_0_gram4_run : box22705_0_gram2_right.bind (run row22705Orientation.signs 40 0x70b676b470b460b4b064b08370b2b3a2b472b742764260424231403164b06490b460b2402130321042b721b760b4b264b064b083b3a243a2423140316490b13042b760b4b264b06442a343a242314031) = box22705_0_gram4_run32 :=
  run_from_eq row22705Orientation.signs 32 8 0x70b676b470b460b4b064b08370b2b3a2b472b742764260424231403164b06490b460b2402130321042b721b760b4b264b064b083b3a243a2423140316490b13042b760b4b264b06442a343a242314031 box22705_0_gram4_run0_eq (box22705_0_gram4_run32_eq)

def box22705_0_gram4 : Tree 12 := .close 40 0x70b676b470b460b4b064b08370b2b3a2b472b742764260424231403164b06490b460b2402130321042b721b760b4b264b064b083b3a243a2423140316490b13042b760b4b264b06442a343a242314031
private theorem box22705_0_gram4_checked : box22705_0_gram4.checkToFrom row22705Orientation.signs (fun _ => false) box22705_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box22705_0_gram4_run (by decide +kernel)

def box22705_0_gram2 : Tree 12 := .split 15 0xb29692a343a221303210a253215321303210215321303210867421303210 3 4 (114734634508046) box22705_0_gram3 box22705_0_gram4
private theorem box22705_0_gram2_checked : box22705_0_gram2.checkToFrom row22705Orientation.signs (fun _ => false) box22705_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box22705_0_gram2_run box22705_0_gram2_left_eq box22705_0_gram2_right_eq box22705_0_gram3_checked box22705_0_gram4_checked

def box22705_0_gram0 : Tree 12 := .split 34 0x2153b960b9402130321076b4b064b08321538051649021303210b3a5b175b58350832153805121303210b3a55083b57321538051502121303210b1877385215321303210 4 8 (-120796420676990) box22705_0_gram1 box22705_0_gram2
private theorem box22705_0_gram0_checked : box22705_0_gram0.checkToFrom row22705Orientation.signs (fun _ => false) box22705_0_start = true :=
  Tree.checkToFrom_split_eq box22705_0_gram0_run box22705_0_gram0_left_eq box22705_0_gram0_right_eq box22705_0_gram1_checked box22705_0_gram2_checked

def box22705_0 : CoherenceTree 12 := .box box22705_0_gram0

theorem box22705_0_checked : box22705_0.withAngles row22705Pattern row22705Orientation.signs row22705Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22705Pattern) (s := row22705Orientation.signs) (cuts := row22705Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box22705_0_gram0)
    box22705_0_start_eq box22705_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

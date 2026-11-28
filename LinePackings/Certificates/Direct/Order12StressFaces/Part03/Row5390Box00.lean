module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5390 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5390_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5390Pattern row5390Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box5390_0_start : Option (Grid 12) := box5390_0_startRows.map Grid.ofRows
private theorem box5390_0_start_eq : (some (angleStart row5390Pattern row5390Cuts (203787883138514, 205265626766245))) = box5390_0_start := by decide +kernel

private def box5390_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_0_start.bind (run row5390Orientation.signs 8 0x213032106032326121303210326121303210326121303210326121303210326121303210326121303210b1635163326121303210))).map Grid.toRows)
private def box5390_0_gram0_run0 : Option (Grid 12) := box5390_0_gram0_run0Rows.map Grid.ofRows
private theorem box5390_0_gram0_run0_eq : (box5390_0_start.bind (run row5390Orientation.signs 8 0x213032106032326121303210326121303210326121303210326121303210326121303210326121303210b1635163326121303210)) = box5390_0_gram0_run0 := by decide +kernel

private def box5390_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_0_gram0_run0.bind (run row5390Orientation.signs 8 0x213032106032326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5390_0_gram0_run8 : Option (Grid 12) := box5390_0_gram0_run8Rows.map Grid.ofRows
private theorem box5390_0_gram0_run8_eq : (box5390_0_gram0_run0.bind (run row5390Orientation.signs 8 0x213032106032326121303210326121303210326121303210326121303210326121303210)) = box5390_0_gram0_run8 := by decide +kernel

private def box5390_0_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_0_gram0_run8.bind (run row5390Orientation.signs 8 0x2130321060323261213032103261213032103261))).map Grid.toRows)
private def box5390_0_gram0_run16 : Option (Grid 12) := box5390_0_gram0_run16Rows.map Grid.ofRows
private theorem box5390_0_gram0_run16_eq : (box5390_0_gram0_run8.bind (run row5390Orientation.signs 8 0x2130321060323261213032103261213032103261)) = box5390_0_gram0_run16 := by decide +kernel

private def box5390_0_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_0_gram0_run16.bind (run row5390Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box5390_0_gram0_run24 : Option (Grid 12) := box5390_0_gram0_run24Rows.map Grid.ofRows
private theorem box5390_0_gram0_run24_eq : (box5390_0_gram0_run16.bind (run row5390Orientation.signs 2 0x21303210)) = box5390_0_gram0_run24 := by decide +kernel

private theorem box5390_0_gram0_run : box5390_0_start.bind (run row5390Orientation.signs 26 0x213032106032326121303210326121303210326121303210326121303210326121303210326121303210b1635163326121303210) = box5390_0_gram0_run24 :=
  run_from_eq row5390Orientation.signs 8 18 0x213032106032326121303210326121303210326121303210326121303210326121303210326121303210b1635163326121303210 box5390_0_gram0_run0_eq (run_from_eq row5390Orientation.signs 8 10 0x213032106032326121303210326121303210326121303210326121303210326121303210 box5390_0_gram0_run8_eq (run_from_eq row5390Orientation.signs 8 2 0x2130321060323261213032103261213032103261 box5390_0_gram0_run16_eq (box5390_0_gram0_run24_eq)))

private def box5390_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_0_gram0_run24 0 0 5 6 (109437752420077) false).map Grid.toRows)
private def box5390_0_gram0_left : Option (Grid 12) := box5390_0_gram0_leftRows.map Grid.ofRows
private theorem box5390_0_gram0_left_eq : splitChild? row5390Orientation.signs box5390_0_gram0_run24 0 0 5 6 (109437752420077) false = box5390_0_gram0_left := by decide +kernel

private def box5390_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_0_gram0_run24 0 0 5 6 (109437752420077) true).map Grid.toRows)
private def box5390_0_gram0_right : Option (Grid 12) := box5390_0_gram0_rightRows.map Grid.ofRows
private theorem box5390_0_gram0_right_eq : splitChild? row5390Orientation.signs box5390_0_gram0_run24 0 0 5 6 (109437752420077) true = box5390_0_gram0_right := by decide +kernel

private def box5390_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_0_gram0_left.bind (run row5390Orientation.signs 8 0xa1755173a1537153a3b2516271322130321032b5a295b26565b251b3b25321303210b132213032b5b265))).map Grid.toRows)
private def box5390_0_gram1_run0 : Option (Grid 12) := box5390_0_gram1_run0Rows.map Grid.ofRows
private theorem box5390_0_gram1_run0_eq : (box5390_0_gram0_left.bind (run row5390Orientation.signs 8 0xa1755173a1537153a3b2516271322130321032b5a295b26565b251b3b25321303210b132213032b5b265)) = box5390_0_gram1_run0 := by decide +kernel

private def box5390_0_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_0_gram1_run0.bind (run row5390Orientation.signs 8 0xa1755173a1537153a3b2516271322130321032b5a295b26565b2))).map Grid.toRows)
private def box5390_0_gram1_run8 : Option (Grid 12) := box5390_0_gram1_run8Rows.map Grid.ofRows
private theorem box5390_0_gram1_run8_eq : (box5390_0_gram1_run0.bind (run row5390Orientation.signs 8 0xa1755173a1537153a3b2516271322130321032b5a295b26565b2)) = box5390_0_gram1_run8 := by decide +kernel

private def box5390_0_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_0_gram1_run8.bind (run row5390Orientation.signs 5 0xa1755173a1537153a3b2))).map Grid.toRows)
private def box5390_0_gram1_run16 : Option (Grid 12) := box5390_0_gram1_run16Rows.map Grid.ofRows
private theorem box5390_0_gram1_run16_eq : (box5390_0_gram1_run8.bind (run row5390Orientation.signs 5 0xa1755173a1537153a3b2)) = box5390_0_gram1_run16 := by decide +kernel

private theorem box5390_0_gram1_run : box5390_0_gram0_left.bind (run row5390Orientation.signs 21 0xa1755173a1537153a3b2516271322130321032b5a295b26565b251b3b25321303210b132213032b5b265) = box5390_0_gram1_run16 :=
  run_from_eq row5390Orientation.signs 8 13 0xa1755173a1537153a3b2516271322130321032b5a295b26565b251b3b25321303210b132213032b5b265 box5390_0_gram1_run0_eq (run_from_eq row5390Orientation.signs 8 5 0xa1755173a1537153a3b2516271322130321032b5a295b26565b2 box5390_0_gram1_run8_eq (box5390_0_gram1_run16_eq))

def box5390_0_gram1 : Tree 12 := .close 21 0xa1755173a1537153a3b2516271322130321032b5a295b26565b251b3b25321303210b132213032b5b265
private theorem box5390_0_gram1_checked : box5390_0_gram1.checkToFrom row5390Orientation.signs (fun _ => false) box5390_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box5390_0_gram1_run (by decide +kernel)

private def box5390_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_0_gram0_right.bind (run row5390Orientation.signs 8 0x953295613290513093209120321090755062935290526032957097502130321065a797a53295906350629052956151302130762065a7936576535162506260526032326176203210))).map Grid.toRows)
private def box5390_0_gram2_run0 : Option (Grid 12) := box5390_0_gram2_run0Rows.map Grid.ofRows
private theorem box5390_0_gram2_run0_eq : (box5390_0_gram0_right.bind (run row5390Orientation.signs 8 0x953295613290513093209120321090755062935290526032957097502130321065a797a53295906350629052956151302130762065a7936576535162506260526032326176203210)) = box5390_0_gram2_run0 := by decide +kernel

private def box5390_0_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_0_gram2_run0.bind (run row5390Orientation.signs 8 0x953295613290513093209120321090755062935290526032957097502130321065a797a53295906350629052956151302130762065a79365))).map Grid.toRows)
private def box5390_0_gram2_run8 : Option (Grid 12) := box5390_0_gram2_run8Rows.map Grid.ofRows
private theorem box5390_0_gram2_run8_eq : (box5390_0_gram2_run0.bind (run row5390Orientation.signs 8 0x953295613290513093209120321090755062935290526032957097502130321065a797a53295906350629052956151302130762065a79365)) = box5390_0_gram2_run8 := by decide +kernel

private def box5390_0_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_0_gram2_run8.bind (run row5390Orientation.signs 8 0x953295613290513093209120321090755062935290526032957097502130321065a797a532959063))).map Grid.toRows)
private def box5390_0_gram2_run16 : Option (Grid 12) := box5390_0_gram2_run16Rows.map Grid.ofRows
private theorem box5390_0_gram2_run16_eq : (box5390_0_gram2_run8.bind (run row5390Orientation.signs 8 0x953295613290513093209120321090755062935290526032957097502130321065a797a532959063)) = box5390_0_gram2_run16 := by decide +kernel

private def box5390_0_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_0_gram2_run16.bind (run row5390Orientation.signs 8 0x953295613290513093209120321090755062935290526032))).map Grid.toRows)
private def box5390_0_gram2_run24 : Option (Grid 12) := box5390_0_gram2_run24Rows.map Grid.ofRows
private theorem box5390_0_gram2_run24_eq : (box5390_0_gram2_run16.bind (run row5390Orientation.signs 8 0x953295613290513093209120321090755062935290526032)) = box5390_0_gram2_run24 := by decide +kernel

private def box5390_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_0_gram2_run24.bind (run row5390Orientation.signs 4 0x9532956132905130))).map Grid.toRows)
private def box5390_0_gram2_run32 : Option (Grid 12) := box5390_0_gram2_run32Rows.map Grid.ofRows
private theorem box5390_0_gram2_run32_eq : (box5390_0_gram2_run24.bind (run row5390Orientation.signs 4 0x9532956132905130)) = box5390_0_gram2_run32 := by decide +kernel

private theorem box5390_0_gram2_run : box5390_0_gram0_right.bind (run row5390Orientation.signs 36 0x953295613290513093209120321090755062935290526032957097502130321065a797a53295906350629052956151302130762065a7936576535162506260526032326176203210) = box5390_0_gram2_run32 :=
  run_from_eq row5390Orientation.signs 8 28 0x953295613290513093209120321090755062935290526032957097502130321065a797a53295906350629052956151302130762065a7936576535162506260526032326176203210 box5390_0_gram2_run0_eq (run_from_eq row5390Orientation.signs 8 20 0x953295613290513093209120321090755062935290526032957097502130321065a797a53295906350629052956151302130762065a79365 box5390_0_gram2_run8_eq (run_from_eq row5390Orientation.signs 8 12 0x953295613290513093209120321090755062935290526032957097502130321065a797a532959063 box5390_0_gram2_run16_eq (run_from_eq row5390Orientation.signs 8 4 0x953295613290513093209120321090755062935290526032 box5390_0_gram2_run24_eq (box5390_0_gram2_run32_eq))))

def box5390_0_gram2 : Tree 12 := .close 36 0x953295613290513093209120321090755062935290526032957097502130321065a797a53295906350629052956151302130762065a7936576535162506260526032326176203210
private theorem box5390_0_gram2_checked : box5390_0_gram2.checkToFrom row5390Orientation.signs (fun _ => false) box5390_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box5390_0_gram2_run (by decide +kernel)

def box5390_0_gram0 : Tree 12 := .split 26 0x213032106032326121303210326121303210326121303210326121303210326121303210326121303210b1635163326121303210 5 6 (109437752420077) box5390_0_gram1 box5390_0_gram2
private theorem box5390_0_gram0_checked : box5390_0_gram0.checkToFrom row5390Orientation.signs (fun _ => false) box5390_0_start = true :=
  Tree.checkToFrom_split_eq box5390_0_gram0_run box5390_0_gram0_left_eq box5390_0_gram0_right_eq box5390_0_gram1_checked box5390_0_gram2_checked

def box5390_0 : CoherenceTree 12 := .box box5390_0_gram0

theorem box5390_0_checked : box5390_0.withAngles row5390Pattern row5390Orientation.signs row5390Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5390Pattern) (s := row5390Orientation.signs) (cuts := row5390Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box5390_0_gram0)
    box5390_0_start_eq box5390_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

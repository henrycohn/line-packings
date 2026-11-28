module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_7_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram262_right.bind (run row18909Orientation.signs 31 0x2195925365929532321021959253953221303210219595322130321021959532213032102195925395322130321021959253953221303210219592539532))).map Grid.toRows)
private def box18909_7_gram282_run0 : Option (Grid 12) := box18909_7_gram282_run0Rows.map Grid.ofRows
private theorem box18909_7_gram282_run0_eq : (box18909_7_gram262_right.bind (run row18909Orientation.signs 31 0x2195925365929532321021959253953221303210219595322130321021959532213032102195925395322130321021959253953221303210219592539532)) = box18909_7_gram282_run0 := by decide +kernel

private theorem box18909_7_gram282_run : box18909_7_gram262_right.bind (run row18909Orientation.signs 31 0x2195925365929532321021959253953221303210219595322130321021959532213032102195925395322130321021959253953221303210219592539532) = box18909_7_gram282_run0 :=
  box18909_7_gram282_run0_eq

private def box18909_7_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram282_run0 0 0 1 9 (110805025951411) false).map Grid.toRows)
private def box18909_7_gram282_left : Option (Grid 12) := box18909_7_gram282_leftRows.map Grid.ofRows
private theorem box18909_7_gram282_left_eq : splitChild? row18909Orientation.signs box18909_7_gram282_run0 0 0 1 9 (110805025951411) false = box18909_7_gram282_left := by decide +kernel

private def box18909_7_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram282_run0 0 0 1 9 (110805025951411) true).map Grid.toRows)
private def box18909_7_gram282_right : Option (Grid 12) := box18909_7_gram282_rightRows.map Grid.ofRows
private theorem box18909_7_gram282_right_eq : splitChild? row18909Orientation.signs box18909_7_gram282_run0 0 0 1 9 (110805025951411) true = box18909_7_gram282_right := by decide +kernel

private def box18909_7_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram282_left.bind (run row18909Orientation.signs 15 0x105353626321532150212130321063956195219561529532932121303210))).map Grid.toRows)
private def box18909_7_gram283_run0 : Option (Grid 12) := box18909_7_gram283_run0Rows.map Grid.ofRows
private theorem box18909_7_gram283_run0_eq : (box18909_7_gram282_left.bind (run row18909Orientation.signs 15 0x105353626321532150212130321063956195219561529532932121303210)) = box18909_7_gram283_run0 := by decide +kernel

private theorem box18909_7_gram283_run : box18909_7_gram282_left.bind (run row18909Orientation.signs 15 0x105353626321532150212130321063956195219561529532932121303210) = box18909_7_gram283_run0 :=
  box18909_7_gram283_run0_eq

def box18909_7_gram283 : Tree 12 := .close 15 0x105353626321532150212130321063956195219561529532932121303210
private theorem box18909_7_gram283_checked : box18909_7_gram283.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram282_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram283_run (by decide +kernel)

private def box18909_7_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram282_right.bind (run row18909Orientation.signs 32 0x20616021216061202153536260526051632150212130321021956194917450629532749160515021213032102195619491749532749164512130321063952195719461949174649261527491549142914231))).map Grid.toRows)
private def box18909_7_gram284_run0 : Option (Grid 12) := box18909_7_gram284_run0Rows.map Grid.ofRows
private theorem box18909_7_gram284_run0_eq : (box18909_7_gram282_right.bind (run row18909Orientation.signs 32 0x20616021216061202153536260526051632150212130321021956194917450629532749160515021213032102195619491749532749164512130321063952195719461949174649261527491549142914231)) = box18909_7_gram284_run0 := by decide +kernel

private def box18909_7_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram284_run0.bind (run row18909Orientation.signs 9 0x206160212160612021535362605260516321))).map Grid.toRows)
private def box18909_7_gram284_run32 : Option (Grid 12) := box18909_7_gram284_run32Rows.map Grid.ofRows
private theorem box18909_7_gram284_run32_eq : (box18909_7_gram284_run0.bind (run row18909Orientation.signs 9 0x206160212160612021535362605260516321)) = box18909_7_gram284_run32 := by decide +kernel

private theorem box18909_7_gram284_run : box18909_7_gram282_right.bind (run row18909Orientation.signs 41 0x20616021216061202153536260526051632150212130321021956194917450629532749160515021213032102195619491749532749164512130321063952195719461949174649261527491549142914231) = box18909_7_gram284_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x20616021216061202153536260526051632150212130321021956194917450629532749160515021213032102195619491749532749164512130321063952195719461949174649261527491549142914231 box18909_7_gram284_run0_eq (box18909_7_gram284_run32_eq)

def box18909_7_gram284 : Tree 12 := .close 41 0x20616021216061202153536260526051632150212130321021956194917450629532749160515021213032102195619491749532749164512130321063952195719461949174649261527491549142914231
private theorem box18909_7_gram284_checked : box18909_7_gram284.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram282_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram284_run (by decide +kernel)

def box18909_7_gram282 : Tree 12 := .split 31 0x2195925365929532321021959253953221303210219595322130321021959532213032102195925395322130321021959253953221303210219592539532 1 9 (110805025951411) box18909_7_gram283 box18909_7_gram284
theorem box18909_7_gram282_checked : box18909_7_gram282.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram262_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram282_run box18909_7_gram282_left_eq box18909_7_gram282_right_eq box18909_7_gram283_checked box18909_7_gram284_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

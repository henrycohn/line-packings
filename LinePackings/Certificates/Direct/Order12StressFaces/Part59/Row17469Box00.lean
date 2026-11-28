module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17469Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17469Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17469 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17469_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17469Pattern row17469Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box17469_0_start : Option (Grid 12) := box17469_0_startRows.map Grid.ofRows
private theorem box17469_0_start_eq : (some (angleStart row17469Pattern row17469Cuts (203787883138514, 205265626766245))) = box17469_0_start := by decide +kernel

private def box17469_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17469_0_start.bind (run row17469Orientation.signs 14 0x71302130b2877395709587b28032328097a5508273528032b2813280))).map Grid.toRows)
private def box17469_0_gram0_run0 : Option (Grid 12) := box17469_0_gram0_run0Rows.map Grid.ofRows
private theorem box17469_0_gram0_run0_eq : (box17469_0_start.bind (run row17469Orientation.signs 14 0x71302130b2877395709587b28032328097a5508273528032b2813280)) = box17469_0_gram0_run0 := by decide +kernel

private theorem box17469_0_gram0_run : box17469_0_start.bind (run row17469Orientation.signs 14 0x71302130b2877395709587b28032328097a5508273528032b2813280) = box17469_0_gram0_run0 :=
  box17469_0_gram0_run0_eq

private def box17469_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17469Orientation.signs box17469_0_gram0_run0 0 0 0 8 (89218364127471) false).map Grid.toRows)
private def box17469_0_gram0_left : Option (Grid 12) := box17469_0_gram0_leftRows.map Grid.ofRows
private theorem box17469_0_gram0_left_eq : splitChild? row17469Orientation.signs box17469_0_gram0_run0 0 0 0 8 (89218364127471) false = box17469_0_gram0_left := by decide +kernel

private def box17469_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17469Orientation.signs box17469_0_gram0_run0 0 0 0 8 (89218364127471) true).map Grid.toRows)
private def box17469_0_gram0_right : Option (Grid 12) := box17469_0_gram0_rightRows.map Grid.ofRows
private theorem box17469_0_gram0_right_eq : splitChild? row17469Orientation.signs box17469_0_gram0_run0 0 0 0 8 (89218364127471) true = box17469_0_gram0_right := by decide +kernel

private def box17469_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17469_0_gram0_left.bind (run row17469Orientation.signs 32 0xb097b09697a570959782b082708260825082b972986287b1b981b28187909280918071802180b960983081307120b287958692868093b98387b2b382b082b281218098609830))).map Grid.toRows)
private def box17469_0_gram1_run0 : Option (Grid 12) := box17469_0_gram1_run0Rows.map Grid.ofRows
private theorem box17469_0_gram1_run0_eq : (box17469_0_gram0_left.bind (run row17469Orientation.signs 32 0xb097b09697a570959782b082708260825082b972986287b1b981b28187909280918071802180b960983081307120b287958692868093b98387b2b382b082b281218098609830)) = box17469_0_gram1_run0 := by decide +kernel

private def box17469_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17469_0_gram1_run0.bind (run row17469Orientation.signs 3 0xb097b09697a5))).map Grid.toRows)
private def box17469_0_gram1_run32 : Option (Grid 12) := box17469_0_gram1_run32Rows.map Grid.ofRows
private theorem box17469_0_gram1_run32_eq : (box17469_0_gram1_run0.bind (run row17469Orientation.signs 3 0xb097b09697a5)) = box17469_0_gram1_run32 := by decide +kernel

private theorem box17469_0_gram1_run : box17469_0_gram0_left.bind (run row17469Orientation.signs 35 0xb097b09697a570959782b082708260825082b972986287b1b981b28187909280918071802180b960983081307120b287958692868093b98387b2b382b082b281218098609830) = box17469_0_gram1_run32 :=
  run_from_eq row17469Orientation.signs 32 3 0xb097b09697a570959782b082708260825082b972986287b1b981b28187909280918071802180b960983081307120b287958692868093b98387b2b382b082b281218098609830 box17469_0_gram1_run0_eq (box17469_0_gram1_run32_eq)

def box17469_0_gram1 : Tree 12 := .close 35 0xb097b09697a570959782b082708260825082b972986287b1b981b28187909280918071802180b960983081307120b287958692868093b98387b2b382b082b281218098609830
private theorem box17469_0_gram1_checked : box17469_0_gram1.checkToFrom row17469Orientation.signs (fun _ => false) box17469_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box17469_0_gram1_run (by decide +kernel)

private def box17469_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17469_0_gram0_right.bind (run row17469Orientation.signs 31 0x807373827082803287b1328081307182803287b1328071808730813021303210803287b13280218081307130213073957095803232809750508280323280))).map Grid.toRows)
private def box17469_0_gram2_run0 : Option (Grid 12) := box17469_0_gram2_run0Rows.map Grid.ofRows
private theorem box17469_0_gram2_run0_eq : (box17469_0_gram0_right.bind (run row17469Orientation.signs 31 0x807373827082803287b1328081307182803287b1328071808730813021303210803287b13280218081307130213073957095803232809750508280323280)) = box17469_0_gram2_run0 := by decide +kernel

private theorem box17469_0_gram2_run : box17469_0_gram0_right.bind (run row17469Orientation.signs 31 0x807373827082803287b1328081307182803287b1328071808730813021303210803287b13280218081307130213073957095803232809750508280323280) = box17469_0_gram2_run0 :=
  box17469_0_gram2_run0_eq

def box17469_0_gram2 : Tree 12 := .close 31 0x807373827082803287b1328081307182803287b1328071808730813021303210803287b13280218081307130213073957095803232809750508280323280
private theorem box17469_0_gram2_checked : box17469_0_gram2.checkToFrom row17469Orientation.signs (fun _ => false) box17469_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box17469_0_gram2_run (by decide +kernel)

def box17469_0_gram0 : Tree 12 := .split 14 0x71302130b2877395709587b28032328097a5508273528032b2813280 0 8 (89218364127471) box17469_0_gram1 box17469_0_gram2
private theorem box17469_0_gram0_checked : box17469_0_gram0.checkToFrom row17469Orientation.signs (fun _ => false) box17469_0_start = true :=
  Tree.checkToFrom_split_eq box17469_0_gram0_run box17469_0_gram0_left_eq box17469_0_gram0_right_eq box17469_0_gram1_checked box17469_0_gram2_checked

def box17469_0 : CoherenceTree 12 := .box box17469_0_gram0

theorem box17469_0_checked : box17469_0.withAngles row17469Pattern row17469Orientation.signs row17469Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17469Pattern) (s := row17469Orientation.signs) (cuts := row17469Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box17469_0_gram0)
    box17469_0_start_eq box17469_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

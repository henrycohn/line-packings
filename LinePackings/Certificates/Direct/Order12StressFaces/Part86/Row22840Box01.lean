module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22840 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22840_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22840Pattern row22840Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box22840_1_start : Option (Grid 12) := box22840_1_startRows.map Grid.ofRows
private theorem box22840_1_start_eq : (some (angleStart row22840Pattern row22840Cuts (205265626766245, 206743370393976))) = box22840_1_start := by decide +kernel

private def box22840_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_1_start.bind (run row22840Orientation.signs 32 0xa287b185a1746193857382738173217363427532713287a153717321432121303210a194917421737532713273212130321021739143321021737132432121303210217321303210217321303210217321303210217321303210217321303210215321303210a18421532130321043a92153327021303210))).map Grid.toRows)
private def box22840_1_gram0_run0 : Option (Grid 12) := box22840_1_gram0_run0Rows.map Grid.ofRows
private theorem box22840_1_gram0_run0_eq : (box22840_1_start.bind (run row22840Orientation.signs 32 0xa287b185a1746193857382738173217363427532713287a153717321432121303210a194917421737532713273212130321021739143321021737132432121303210217321303210217321303210217321303210217321303210217321303210215321303210a18421532130321043a92153327021303210)) = box22840_1_gram0_run0 := by decide +kernel

private def box22840_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_1_gram0_run0.bind (run row22840Orientation.signs 28 0xa287b185a1746193857382738173217363427532713287a153717321432121303210a1949174217375327132732121303210217391433210))).map Grid.toRows)
private def box22840_1_gram0_run32 : Option (Grid 12) := box22840_1_gram0_run32Rows.map Grid.ofRows
private theorem box22840_1_gram0_run32_eq : (box22840_1_gram0_run0.bind (run row22840Orientation.signs 28 0xa287b185a1746193857382738173217363427532713287a153717321432121303210a1949174217375327132732121303210217391433210)) = box22840_1_gram0_run32 := by decide +kernel

private theorem box22840_1_gram0_run : box22840_1_start.bind (run row22840Orientation.signs 60 0xa287b185a1746193857382738173217363427532713287a153717321432121303210a194917421737532713273212130321021739143321021737132432121303210217321303210217321303210217321303210217321303210217321303210215321303210a18421532130321043a92153327021303210) = box22840_1_gram0_run32 :=
  run_from_eq row22840Orientation.signs 32 28 0xa287b185a1746193857382738173217363427532713287a153717321432121303210a194917421737532713273212130321021739143321021737132432121303210217321303210217321303210217321303210217321303210217321303210215321303210a18421532130321043a92153327021303210 box22840_1_gram0_run0_eq (box22840_1_gram0_run32_eq)

private def box22840_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_1_gram0_run32 0 0 1 9 (183354020783409) false).map Grid.toRows)
private def box22840_1_gram0_left : Option (Grid 12) := box22840_1_gram0_leftRows.map Grid.ofRows
private theorem box22840_1_gram0_left_eq : splitChild? row22840Orientation.signs box22840_1_gram0_run32 0 0 1 9 (183354020783409) false = box22840_1_gram0_left := by decide +kernel

private def box22840_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_1_gram0_run32 0 0 1 9 (183354020783409) true).map Grid.toRows)
private def box22840_1_gram0_right : Option (Grid 12) := box22840_1_gram0_rightRows.map Grid.ofRows
private theorem box22840_1_gram0_right_eq : splitChild? row22840Orientation.signs box22840_1_gram0_run32 0 0 1 9 (183354020783409) true = box22840_1_gram0_right := by decide +kernel

private def box22840_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_1_gram0_left.bind (run row22840Orientation.signs 5 0x20717031732171947032))).map Grid.toRows)
private def box22840_1_gram1_run0 : Option (Grid 12) := box22840_1_gram1_run0Rows.map Grid.ofRows
private theorem box22840_1_gram1_run0_eq : (box22840_1_gram0_left.bind (run row22840Orientation.signs 5 0x20717031732171947032)) = box22840_1_gram1_run0 := by decide +kernel

private theorem box22840_1_gram1_run : box22840_1_gram0_left.bind (run row22840Orientation.signs 5 0x20717031732171947032) = box22840_1_gram1_run0 :=
  box22840_1_gram1_run0_eq

def box22840_1_gram1 : Tree 12 := .close 5 0x20717031732171947032
private theorem box22840_1_gram1_checked : box22840_1_gram1.checkToFrom row22840Orientation.signs (fun _ => false) box22840_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box22840_1_gram1_run (by decide +kernel)

private def box22840_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_1_gram0_right.bind (run row22840Orientation.signs 32 0xb783b762b35287a1b2a1ba8176815371a27173212130321061b8b175a1946193b78381732173b762b352864263427532713287a184a1b2a182a14391ba81768186715371a2717321619021303210))).map Grid.toRows)
private def box22840_1_gram2_run0 : Option (Grid 12) := box22840_1_gram2_run0Rows.map Grid.ofRows
private theorem box22840_1_gram2_run0_eq : (box22840_1_gram0_right.bind (run row22840Orientation.signs 32 0xb783b762b35287a1b2a1ba8176815371a27173212130321061b8b175a1946193b78381732173b762b352864263427532713287a184a1b2a182a14391ba81768186715371a2717321619021303210)) = box22840_1_gram2_run0 := by decide +kernel

private def box22840_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_1_gram2_run0.bind (run row22840Orientation.signs 7 0xb783b762b35287a1b2a1ba817681))).map Grid.toRows)
private def box22840_1_gram2_run32 : Option (Grid 12) := box22840_1_gram2_run32Rows.map Grid.ofRows
private theorem box22840_1_gram2_run32_eq : (box22840_1_gram2_run0.bind (run row22840Orientation.signs 7 0xb783b762b35287a1b2a1ba817681)) = box22840_1_gram2_run32 := by decide +kernel

private theorem box22840_1_gram2_run : box22840_1_gram0_right.bind (run row22840Orientation.signs 39 0xb783b762b35287a1b2a1ba8176815371a27173212130321061b8b175a1946193b78381732173b762b352864263427532713287a184a1b2a182a14391ba81768186715371a2717321619021303210) = box22840_1_gram2_run32 :=
  run_from_eq row22840Orientation.signs 32 7 0xb783b762b35287a1b2a1ba8176815371a27173212130321061b8b175a1946193b78381732173b762b352864263427532713287a184a1b2a182a14391ba81768186715371a2717321619021303210 box22840_1_gram2_run0_eq (box22840_1_gram2_run32_eq)

def box22840_1_gram2 : Tree 12 := .close 39 0xb783b762b35287a1b2a1ba8176815371a27173212130321061b8b175a1946193b78381732173b762b352864263427532713287a184a1b2a182a14391ba81768186715371a2717321619021303210
private theorem box22840_1_gram2_checked : box22840_1_gram2.checkToFrom row22840Orientation.signs (fun _ => false) box22840_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box22840_1_gram2_run (by decide +kernel)

def box22840_1_gram0 : Tree 12 := .split 60 0xa287b185a1746193857382738173217363427532713287a153717321432121303210a194917421737532713273212130321021739143321021737132432121303210217321303210217321303210217321303210217321303210217321303210215321303210a18421532130321043a92153327021303210 1 9 (183354020783409) box22840_1_gram1 box22840_1_gram2
private theorem box22840_1_gram0_checked : box22840_1_gram0.checkToFrom row22840Orientation.signs (fun _ => false) box22840_1_start = true :=
  Tree.checkToFrom_split_eq box22840_1_gram0_run box22840_1_gram0_left_eq box22840_1_gram0_right_eq box22840_1_gram1_checked box22840_1_gram2_checked

def box22840_1 : CoherenceTree 12 := .box box22840_1_gram0

theorem box22840_1_checked : box22840_1.withAngles row22840Pattern row22840Orientation.signs row22840Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22840Pattern) (s := row22840Orientation.signs) (cuts := row22840Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box22840_1_gram0)
    box22840_1_start_eq box22840_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

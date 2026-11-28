module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1822_left.bind (run row27686Orientation.signs 19 0x213061203210827370322130321021303210a273823021303210917321734371327197318731))).map Grid.toRows)
private def box27686_21_gram1823_run0 : Option (Grid 12) := box27686_21_gram1823_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1823_run0_eq : (box27686_21_gram1822_left.bind (run row27686Orientation.signs 19 0x213061203210827370322130321021303210a273823021303210917321734371327197318731)) = box27686_21_gram1823_run0 := by decide +kernel

private theorem box27686_21_gram1823_run : box27686_21_gram1822_left.bind (run row27686Orientation.signs 19 0x213061203210827370322130321021303210a273823021303210917321734371327197318731) = box27686_21_gram1823_run0 :=
  box27686_21_gram1823_run0_eq

private def box27686_21_gram1823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1823_run0 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram1823_left : Option (Grid 12) := box27686_21_gram1823_leftRows.map Grid.ofRows
private theorem box27686_21_gram1823_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1823_run0 0 0 1 10 (93538505663265) false = box27686_21_gram1823_left := by decide +kernel

private def box27686_21_gram1823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1823_run0 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram1823_right : Option (Grid 12) := box27686_21_gram1823_rightRows.map Grid.ofRows
private theorem box27686_21_gram1823_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1823_run0 0 0 1 10 (93538505663265) true = box27686_21_gram1823_right := by decide +kernel

private def box27686_21_gram1824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1823_left.bind (run row27686Orientation.signs 9 0x71a881a787a1873171a881a787a282a1a271))).map Grid.toRows)
private def box27686_21_gram1824_run0 : Option (Grid 12) := box27686_21_gram1824_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1824_run0_eq : (box27686_21_gram1823_left.bind (run row27686Orientation.signs 9 0x71a881a787a1873171a881a787a282a1a271)) = box27686_21_gram1824_run0 := by decide +kernel

private theorem box27686_21_gram1824_run : box27686_21_gram1823_left.bind (run row27686Orientation.signs 9 0x71a881a787a1873171a881a787a282a1a271) = box27686_21_gram1824_run0 :=
  box27686_21_gram1824_run0_eq

def box27686_21_gram1824 : Tree 12 := .close 9 0x71a881a787a1873171a881a787a282a1a271
private theorem box27686_21_gram1824_checked : box27686_21_gram1824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1823_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1824_run (by decide +kernel)

private def box27686_21_gram1825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1823_right.bind (run row27686Orientation.signs 12 0x4031435163205471a051a3216021502175a152a1a471a271))).map Grid.toRows)
private def box27686_21_gram1825_run0 : Option (Grid 12) := box27686_21_gram1825_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1825_run0_eq : (box27686_21_gram1823_right.bind (run row27686Orientation.signs 12 0x4031435163205471a051a3216021502175a152a1a471a271)) = box27686_21_gram1825_run0 := by decide +kernel

private theorem box27686_21_gram1825_run : box27686_21_gram1823_right.bind (run row27686Orientation.signs 12 0x4031435163205471a051a3216021502175a152a1a471a271) = box27686_21_gram1825_run0 :=
  box27686_21_gram1825_run0_eq

private def box27686_21_gram1825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1825_run0 0 0 3 7 (133007108024495) false).map Grid.toRows)
private def box27686_21_gram1825_left : Option (Grid 12) := box27686_21_gram1825_leftRows.map Grid.ofRows
private theorem box27686_21_gram1825_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1825_run0 0 0 3 7 (133007108024495) false = box27686_21_gram1825_left := by decide +kernel

private def box27686_21_gram1825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1825_run0 0 0 3 7 (133007108024495) true).map Grid.toRows)
private def box27686_21_gram1825_right : Option (Grid 12) := box27686_21_gram1825_rightRows.map Grid.ofRows
private theorem box27686_21_gram1825_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1825_run0 0 0 3 7 (133007108024495) true = box27686_21_gram1825_right := by decide +kernel

private def box27686_21_gram1826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1825_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861a59671a62186217621984061a5a62161a57653a62184a08490983061a5807387a282a1a62184a082a06173a07380737031))).map Grid.toRows)
private def box27686_21_gram1826_run0 : Option (Grid 12) := box27686_21_gram1826_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1826_run0_eq : (box27686_21_gram1825_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861a59671a62186217621984061a5a62161a57653a62184a08490983061a5807387a282a1a62184a082a06173a07380737031)) = box27686_21_gram1826_run0 := by decide +kernel

private def box27686_21_gram1826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1826_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_21_gram1826_run32 : Option (Grid 12) := box27686_21_gram1826_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1826_run32_eq : (box27686_21_gram1826_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_21_gram1826_run32 := by decide +kernel

private theorem box27686_21_gram1826_run : box27686_21_gram1825_left.bind (run row27686Orientation.signs 33 0x86b996b898b696718621762186b996b861a59671a62186217621984061a5a62161a57653a62184a08490983061a5807387a282a1a62184a082a06173a07380737031) = box27686_21_gram1826_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b696718621762186b996b861a59671a62186217621984061a5a62161a57653a62184a08490983061a5807387a282a1a62184a082a06173a07380737031 box27686_21_gram1826_run0_eq (box27686_21_gram1826_run32_eq)

def box27686_21_gram1826 : Tree 12 := .close 33 0x86b996b898b696718621762186b996b861a59671a62186217621984061a5a62161a57653a62184a08490983061a5807387a282a1a62184a082a06173a07380737031
private theorem box27686_21_gram1826_checked : box27686_21_gram1826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1825_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1826_run (by decide +kernel)

private def box27686_21_gram1827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1825_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_21_gram1827_run0 : Option (Grid 12) := box27686_21_gram1827_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1827_run0_eq : (box27686_21_gram1825_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_21_gram1827_run0 := by decide +kernel

private theorem box27686_21_gram1827_run : box27686_21_gram1825_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_21_gram1827_run0 :=
  box27686_21_gram1827_run0_eq

def box27686_21_gram1827 : Tree 12 := .close 2 0xa1757531
private theorem box27686_21_gram1827_checked : box27686_21_gram1827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1825_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1827_run (by decide +kernel)

def box27686_21_gram1825 : Tree 12 := .split 12 0x4031435163205471a051a3216021502175a152a1a471a271 3 7 (133007108024495) box27686_21_gram1826 box27686_21_gram1827
private theorem box27686_21_gram1825_checked : box27686_21_gram1825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1823_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1825_run box27686_21_gram1825_left_eq box27686_21_gram1825_right_eq box27686_21_gram1826_checked box27686_21_gram1827_checked

def box27686_21_gram1823 : Tree 12 := .split 19 0x213061203210827370322130321021303210a273823021303210917321734371327197318731 1 10 (93538505663265) box27686_21_gram1824 box27686_21_gram1825
theorem box27686_21_gram1823_checked : box27686_21_gram1823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1822_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1823_run box27686_21_gram1823_left_eq box27686_21_gram1823_right_eq box27686_21_gram1824_checked box27686_21_gram1825_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

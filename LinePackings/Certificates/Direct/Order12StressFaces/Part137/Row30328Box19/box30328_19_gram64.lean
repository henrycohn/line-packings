module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram2_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7))).map Grid.toRows)
private def box30328_19_gram64_run0 : Option (Grid 12) := box30328_19_gram64_run0Rows.map Grid.ofRows
private theorem box30328_19_gram64_run0_eq : (box30328_19_gram2_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7)) = box30328_19_gram64_run0 := by decide +kernel

private theorem box30328_19_gram64_run : box30328_19_gram2_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7) = box30328_19_gram64_run0 :=
  box30328_19_gram64_run0_eq

private def box30328_19_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram64_run0 0 0 0 5 (69766550867536) false).map Grid.toRows)
private def box30328_19_gram64_left : Option (Grid 12) := box30328_19_gram64_leftRows.map Grid.ofRows
private theorem box30328_19_gram64_left_eq : splitChild? row30328Orientation.signs box30328_19_gram64_run0 0 0 0 5 (69766550867536) false = box30328_19_gram64_left := by decide +kernel

private def box30328_19_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram64_run0 0 0 0 5 (69766550867536) true).map Grid.toRows)
private def box30328_19_gram64_right : Option (Grid 12) := box30328_19_gram64_rightRows.map Grid.ofRows
private theorem box30328_19_gram64_right_eq : splitChild? row30328Orientation.signs box30328_19_gram64_run0 0 0 0 5 (69766550867536) true = box30328_19_gram64_right := by decide +kernel

private def box30328_19_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram64_left.bind (run row30328Orientation.signs 8 0x65707560765065206075605250212150))).map Grid.toRows)
private def box30328_19_gram65_run0 : Option (Grid 12) := box30328_19_gram65_run0Rows.map Grid.ofRows
private theorem box30328_19_gram65_run0_eq : (box30328_19_gram64_left.bind (run row30328Orientation.signs 8 0x65707560765065206075605250212150)) = box30328_19_gram65_run0 := by decide +kernel

private theorem box30328_19_gram65_run : box30328_19_gram64_left.bind (run row30328Orientation.signs 8 0x65707560765065206075605250212150) = box30328_19_gram65_run0 :=
  box30328_19_gram65_run0_eq

def box30328_19_gram65 : Tree 12 := .close 8 0x65707560765065206075605250212150
private theorem box30328_19_gram65_checked : box30328_19_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram64_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram65_run (by decide +kernel)

private def box30328_19_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram64_right.bind (run row30328Orientation.signs 32 0x50b7b0a7a08570858075b052758085708750a8b77085ba75b265807387507085807387506520807360758765706575606520607575606520607565206075652060756052))).map Grid.toRows)
private def box30328_19_gram66_run0 : Option (Grid 12) := box30328_19_gram66_run0Rows.map Grid.ofRows
private theorem box30328_19_gram66_run0_eq : (box30328_19_gram64_right.bind (run row30328Orientation.signs 32 0x50b7b0a7a08570858075b052758085708750a8b77085ba75b265807387507085807387506520807360758765706575606520607575606520607565206075652060756052)) = box30328_19_gram66_run0 := by decide +kernel

private def box30328_19_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram66_run0.bind (run row30328Orientation.signs 2 0x50b7b0a7))).map Grid.toRows)
private def box30328_19_gram66_run32 : Option (Grid 12) := box30328_19_gram66_run32Rows.map Grid.ofRows
private theorem box30328_19_gram66_run32_eq : (box30328_19_gram66_run0.bind (run row30328Orientation.signs 2 0x50b7b0a7)) = box30328_19_gram66_run32 := by decide +kernel

private theorem box30328_19_gram66_run : box30328_19_gram64_right.bind (run row30328Orientation.signs 34 0x50b7b0a7a08570858075b052758085708750a8b77085ba75b265807387507085807387506520807360758765706575606520607575606520607565206075652060756052) = box30328_19_gram66_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x50b7b0a7a08570858075b052758085708750a8b77085ba75b265807387507085807387506520807360758765706575606520607575606520607565206075652060756052 box30328_19_gram66_run0_eq (box30328_19_gram66_run32_eq)

def box30328_19_gram66 : Tree 12 := .close 34 0x50b7b0a7a08570858075b052758085708750a8b77085ba75b265807387507085807387506520807360758765706575606520607575606520607565206075652060756052
private theorem box30328_19_gram66_checked : box30328_19_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram64_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram66_run (by decide +kernel)

def box30328_19_gram64 : Tree 12 := .split 4 0x65b775a665b765a7 0 5 (69766550867536) box30328_19_gram65 box30328_19_gram66
theorem box30328_19_gram64_checked : box30328_19_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram64_run box30328_19_gram64_left_eq box30328_19_gram64_right_eq box30328_19_gram65_checked box30328_19_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

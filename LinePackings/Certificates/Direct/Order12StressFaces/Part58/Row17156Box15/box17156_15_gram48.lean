module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.Bounds

/-! # Gram checks for row 17156 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram0_right.bind (run row17156Orientation.signs 1 0xb164))).map Grid.toRows)
private def box17156_15_gram48_run0 : Option (Grid 12) := box17156_15_gram48_run0Rows.map Grid.ofRows
private theorem box17156_15_gram48_run0_eq : (box17156_15_gram0_right.bind (run row17156Orientation.signs 1 0xb164)) = box17156_15_gram48_run0 := by decide +kernel

private theorem box17156_15_gram48_run : box17156_15_gram0_right.bind (run row17156Orientation.signs 1 0xb164) = box17156_15_gram48_run0 :=
  box17156_15_gram48_run0_eq

private def box17156_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram48_run0 0 0 1 2 (82942610052858) false).map Grid.toRows)
private def box17156_15_gram48_left : Option (Grid 12) := box17156_15_gram48_leftRows.map Grid.ofRows
private theorem box17156_15_gram48_left_eq : splitChild? row17156Orientation.signs box17156_15_gram48_run0 0 0 1 2 (82942610052858) false = box17156_15_gram48_left := by decide +kernel

private def box17156_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram48_run0 0 0 1 2 (82942610052858) true).map Grid.toRows)
private def box17156_15_gram48_right : Option (Grid 12) := box17156_15_gram48_rightRows.map Grid.ofRows
private theorem box17156_15_gram48_right_eq : splitChild? row17156Orientation.signs box17156_15_gram48_run0 0 0 1 2 (82942610052858) true = box17156_15_gram48_right := by decide +kernel

private def box17156_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram48_left.bind (run row17156Orientation.signs 2 0x43104021))).map Grid.toRows)
private def box17156_15_gram49_run0 : Option (Grid 12) := box17156_15_gram49_run0Rows.map Grid.ofRows
private theorem box17156_15_gram49_run0_eq : (box17156_15_gram48_left.bind (run row17156Orientation.signs 2 0x43104021)) = box17156_15_gram49_run0 := by decide +kernel

private theorem box17156_15_gram49_run : box17156_15_gram48_left.bind (run row17156Orientation.signs 2 0x43104021) = box17156_15_gram49_run0 :=
  box17156_15_gram49_run0_eq

private def box17156_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram49_run0 0 0 1 6 (-77740127095029) false).map Grid.toRows)
private def box17156_15_gram49_left : Option (Grid 12) := box17156_15_gram49_leftRows.map Grid.ofRows
private theorem box17156_15_gram49_left_eq : splitChild? row17156Orientation.signs box17156_15_gram49_run0 0 0 1 6 (-77740127095029) false = box17156_15_gram49_left := by decide +kernel

private def box17156_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram49_run0 0 0 1 6 (-77740127095029) true).map Grid.toRows)
private def box17156_15_gram49_right : Option (Grid 12) := box17156_15_gram49_rightRows.map Grid.ofRows
private theorem box17156_15_gram49_right_eq : splitChild? row17156Orientation.signs box17156_15_gram49_run0 0 0 1 6 (-77740127095029) true = box17156_15_gram49_right := by decide +kernel

private def box17156_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram49_left.bind (run row17156Orientation.signs 1 0xa641))).map Grid.toRows)
private def box17156_15_gram50_run0 : Option (Grid 12) := box17156_15_gram50_run0Rows.map Grid.ofRows
private theorem box17156_15_gram50_run0_eq : (box17156_15_gram49_left.bind (run row17156Orientation.signs 1 0xa641)) = box17156_15_gram50_run0 := by decide +kernel

private theorem box17156_15_gram50_run : box17156_15_gram49_left.bind (run row17156Orientation.signs 1 0xa641) = box17156_15_gram50_run0 :=
  box17156_15_gram50_run0_eq

private def box17156_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram50_run0 0 0 1 2 (56409491003230) false).map Grid.toRows)
private def box17156_15_gram50_left : Option (Grid 12) := box17156_15_gram50_leftRows.map Grid.ofRows
private theorem box17156_15_gram50_left_eq : splitChild? row17156Orientation.signs box17156_15_gram50_run0 0 0 1 2 (56409491003230) false = box17156_15_gram50_left := by decide +kernel

private def box17156_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram50_run0 0 0 1 2 (56409491003230) true).map Grid.toRows)
private def box17156_15_gram50_right : Option (Grid 12) := box17156_15_gram50_rightRows.map Grid.ofRows
private theorem box17156_15_gram50_right_eq : splitChild? row17156Orientation.signs box17156_15_gram50_run0 0 0 1 2 (56409491003230) true = box17156_15_gram50_right := by decide +kernel

private def box17156_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram50_left.bind (run row17156Orientation.signs 4 0xa672a27643213210))).map Grid.toRows)
private def box17156_15_gram51_run0 : Option (Grid 12) := box17156_15_gram51_run0Rows.map Grid.ofRows
private theorem box17156_15_gram51_run0_eq : (box17156_15_gram50_left.bind (run row17156Orientation.signs 4 0xa672a27643213210)) = box17156_15_gram51_run0 := by decide +kernel

private theorem box17156_15_gram51_run : box17156_15_gram50_left.bind (run row17156Orientation.signs 4 0xa672a27643213210) = box17156_15_gram51_run0 :=
  box17156_15_gram51_run0_eq

private def box17156_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram51_run0 0 0 1 6 (-99733248854098) false).map Grid.toRows)
private def box17156_15_gram51_left : Option (Grid 12) := box17156_15_gram51_leftRows.map Grid.ofRows
private theorem box17156_15_gram51_left_eq : splitChild? row17156Orientation.signs box17156_15_gram51_run0 0 0 1 6 (-99733248854098) false = box17156_15_gram51_left := by decide +kernel

private def box17156_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram51_run0 0 0 1 6 (-99733248854098) true).map Grid.toRows)
private def box17156_15_gram51_right : Option (Grid 12) := box17156_15_gram51_rightRows.map Grid.ofRows
private theorem box17156_15_gram51_right_eq : splitChild? row17156Orientation.signs box17156_15_gram51_run0 0 0 1 6 (-99733248854098) true = box17156_15_gram51_right := by decide +kernel

private theorem box17156_15_gram52_run : box17156_15_gram51_left.bind (run row17156Orientation.signs 0 0x0) = box17156_15_gram51_left :=
  run_from_zero row17156Orientation.signs 0 box17156_15_gram51_left

private def box17156_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram51_left 0 0 1 2 (43142931478416) false).map Grid.toRows)
private def box17156_15_gram52_left : Option (Grid 12) := box17156_15_gram52_leftRows.map Grid.ofRows
private theorem box17156_15_gram52_left_eq : splitChild? row17156Orientation.signs box17156_15_gram51_left 0 0 1 2 (43142931478416) false = box17156_15_gram52_left := by decide +kernel

private def box17156_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram51_left 0 0 1 2 (43142931478416) true).map Grid.toRows)
private def box17156_15_gram52_right : Option (Grid 12) := box17156_15_gram52_rightRows.map Grid.ofRows
private theorem box17156_15_gram52_right_eq : splitChild? row17156Orientation.signs box17156_15_gram51_left 0 0 1 2 (43142931478416) true = box17156_15_gram52_right := by decide +kernel

private def box17156_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram52_left.bind (run row17156Orientation.signs 8 0x21644263426132616341632143213210))).map Grid.toRows)
private def box17156_15_gram53_run0 : Option (Grid 12) := box17156_15_gram53_run0Rows.map Grid.ofRows
private theorem box17156_15_gram53_run0_eq : (box17156_15_gram52_left.bind (run row17156Orientation.signs 8 0x21644263426132616341632143213210)) = box17156_15_gram53_run0 := by decide +kernel

private theorem box17156_15_gram53_run : box17156_15_gram52_left.bind (run row17156Orientation.signs 8 0x21644263426132616341632143213210) = box17156_15_gram53_run0 :=
  box17156_15_gram53_run0_eq

def box17156_15_gram53 : Tree 12 := .close 8 0x21644263426132616341632143213210
private theorem box17156_15_gram53_checked : box17156_15_gram53.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram53_run (by decide +kernel)

private def box17156_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram52_right.bind (run row17156Orientation.signs 9 0x32a77362a321632121303261634143213210))).map Grid.toRows)
private def box17156_15_gram54_run0 : Option (Grid 12) := box17156_15_gram54_run0Rows.map Grid.ofRows
private theorem box17156_15_gram54_run0_eq : (box17156_15_gram52_right.bind (run row17156Orientation.signs 9 0x32a77362a321632121303261634143213210)) = box17156_15_gram54_run0 := by decide +kernel

private theorem box17156_15_gram54_run : box17156_15_gram52_right.bind (run row17156Orientation.signs 9 0x32a77362a321632121303261634143213210) = box17156_15_gram54_run0 :=
  box17156_15_gram54_run0_eq

def box17156_15_gram54 : Tree 12 := .close 9 0x32a77362a321632121303261634143213210
private theorem box17156_15_gram54_checked : box17156_15_gram54.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram54_run (by decide +kernel)

def box17156_15_gram52 : Tree 12 := .split 0 0x0 1 2 (43142931478416) box17156_15_gram53 box17156_15_gram54
private theorem box17156_15_gram52_checked : box17156_15_gram52.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram52_run box17156_15_gram52_left_eq box17156_15_gram52_right_eq box17156_15_gram53_checked box17156_15_gram54_checked

private def box17156_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram51_right.bind (run row17156Orientation.signs 8 0x62a7a2b4b263ba613261a64163416310))).map Grid.toRows)
private def box17156_15_gram55_run0 : Option (Grid 12) := box17156_15_gram55_run0Rows.map Grid.ofRows
private theorem box17156_15_gram55_run0_eq : (box17156_15_gram51_right.bind (run row17156Orientation.signs 8 0x62a7a2b4b263ba613261a64163416310)) = box17156_15_gram55_run0 := by decide +kernel

private theorem box17156_15_gram55_run : box17156_15_gram51_right.bind (run row17156Orientation.signs 8 0x62a7a2b4b263ba613261a64163416310) = box17156_15_gram55_run0 :=
  box17156_15_gram55_run0_eq

def box17156_15_gram55 : Tree 12 := .close 8 0x62a7a2b4b263ba613261a64163416310
private theorem box17156_15_gram55_checked : box17156_15_gram55.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram55_run (by decide +kernel)

def box17156_15_gram51 : Tree 12 := .split 4 0xa672a27643213210 1 6 (-99733248854098) box17156_15_gram52 box17156_15_gram55
private theorem box17156_15_gram51_checked : box17156_15_gram51.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram51_run box17156_15_gram51_left_eq box17156_15_gram51_right_eq box17156_15_gram52_checked box17156_15_gram55_checked

private def box17156_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram50_right.bind (run row17156Orientation.signs 2 0x43213210))).map Grid.toRows)
private def box17156_15_gram56_run0 : Option (Grid 12) := box17156_15_gram56_run0Rows.map Grid.ofRows
private theorem box17156_15_gram56_run0_eq : (box17156_15_gram50_right.bind (run row17156Orientation.signs 2 0x43213210)) = box17156_15_gram56_run0 := by decide +kernel

private theorem box17156_15_gram56_run : box17156_15_gram50_right.bind (run row17156Orientation.signs 2 0x43213210) = box17156_15_gram56_run0 :=
  box17156_15_gram56_run0_eq

private def box17156_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram56_run0 0 0 1 6 (-99733248854098) false).map Grid.toRows)
private def box17156_15_gram56_left : Option (Grid 12) := box17156_15_gram56_leftRows.map Grid.ofRows
private theorem box17156_15_gram56_left_eq : splitChild? row17156Orientation.signs box17156_15_gram56_run0 0 0 1 6 (-99733248854098) false = box17156_15_gram56_left := by decide +kernel

private def box17156_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram56_run0 0 0 1 6 (-99733248854098) true).map Grid.toRows)
private def box17156_15_gram56_right : Option (Grid 12) := box17156_15_gram56_rightRows.map Grid.ofRows
private theorem box17156_15_gram56_right_eq : splitChild? row17156Orientation.signs box17156_15_gram56_run0 0 0 1 6 (-99733248854098) true = box17156_15_gram56_right := by decide +kernel

private theorem box17156_15_gram57_run : box17156_15_gram56_left.bind (run row17156Orientation.signs 0 0x0) = box17156_15_gram56_left :=
  run_from_zero row17156Orientation.signs 0 box17156_15_gram56_left

private def box17156_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram56_left 0 0 1 2 (69676050528044) false).map Grid.toRows)
private def box17156_15_gram57_left : Option (Grid 12) := box17156_15_gram57_leftRows.map Grid.ofRows
private theorem box17156_15_gram57_left_eq : splitChild? row17156Orientation.signs box17156_15_gram56_left 0 0 1 2 (69676050528044) false = box17156_15_gram57_left := by decide +kernel

private def box17156_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram56_left 0 0 1 2 (69676050528044) true).map Grid.toRows)
private def box17156_15_gram57_right : Option (Grid 12) := box17156_15_gram57_rightRows.map Grid.ofRows
private theorem box17156_15_gram57_right_eq : splitChild? row17156Orientation.signs box17156_15_gram56_left 0 0 1 2 (69676050528044) true = box17156_15_gram57_right := by decide +kernel

private def box17156_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram57_left.bind (run row17156Orientation.signs 3 0x634143213210))).map Grid.toRows)
private def box17156_15_gram58_run0 : Option (Grid 12) := box17156_15_gram58_run0Rows.map Grid.ofRows
private theorem box17156_15_gram58_run0_eq : (box17156_15_gram57_left.bind (run row17156Orientation.signs 3 0x634143213210)) = box17156_15_gram58_run0 := by decide +kernel

private theorem box17156_15_gram58_run : box17156_15_gram57_left.bind (run row17156Orientation.signs 3 0x634143213210) = box17156_15_gram58_run0 :=
  box17156_15_gram58_run0_eq

private def box17156_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram58_run0 0 0 1 6 (-110729809733632) false).map Grid.toRows)
private def box17156_15_gram58_left : Option (Grid 12) := box17156_15_gram58_leftRows.map Grid.ofRows
private theorem box17156_15_gram58_left_eq : splitChild? row17156Orientation.signs box17156_15_gram58_run0 0 0 1 6 (-110729809733632) false = box17156_15_gram58_left := by decide +kernel

private def box17156_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram58_run0 0 0 1 6 (-110729809733632) true).map Grid.toRows)
private def box17156_15_gram58_right : Option (Grid 12) := box17156_15_gram58_rightRows.map Grid.ofRows
private theorem box17156_15_gram58_right_eq : splitChild? row17156Orientation.signs box17156_15_gram58_run0 0 0 1 6 (-110729809733632) true = box17156_15_gram58_right := by decide +kernel

private def box17156_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram58_left.bind (run row17156Orientation.signs 32 0xa382a372a2818271a261732132a8a27682b5a1b4b2a4a164ba63a672a342b132a6718571a271b3a85197b1a6b2a4a1649163a6727162a64287a1a271ba617120a6727062b13270326031a3216321a276b243a672736263414321a27651424261a641))).map Grid.toRows)
private def box17156_15_gram59_run0 : Option (Grid 12) := box17156_15_gram59_run0Rows.map Grid.ofRows
private theorem box17156_15_gram59_run0_eq : (box17156_15_gram58_left.bind (run row17156Orientation.signs 32 0xa382a372a2818271a261732132a8a27682b5a1b4b2a4a164ba63a672a342b132a6718571a271b3a85197b1a6b2a4a1649163a6727162a64287a1a271ba617120a6727062b13270326031a3216321a276b243a672736263414321a27651424261a641)) = box17156_15_gram59_run0 := by decide +kernel

private def box17156_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram59_run0.bind (run row17156Orientation.signs 17 0xa382a372a2818271a261732132a8a27682b5a1b4b2a4a164ba63a672a342b132a671))).map Grid.toRows)
private def box17156_15_gram59_run32 : Option (Grid 12) := box17156_15_gram59_run32Rows.map Grid.ofRows
private theorem box17156_15_gram59_run32_eq : (box17156_15_gram59_run0.bind (run row17156Orientation.signs 17 0xa382a372a2818271a261732132a8a27682b5a1b4b2a4a164ba63a672a342b132a671)) = box17156_15_gram59_run32 := by decide +kernel

private theorem box17156_15_gram59_run : box17156_15_gram58_left.bind (run row17156Orientation.signs 49 0xa382a372a2818271a261732132a8a27682b5a1b4b2a4a164ba63a672a342b132a6718571a271b3a85197b1a6b2a4a1649163a6727162a64287a1a271ba617120a6727062b13270326031a3216321a276b243a672736263414321a27651424261a641) = box17156_15_gram59_run32 :=
  run_from_eq row17156Orientation.signs 32 17 0xa382a372a2818271a261732132a8a27682b5a1b4b2a4a164ba63a672a342b132a6718571a271b3a85197b1a6b2a4a1649163a6727162a64287a1a271ba617120a6727062b13270326031a3216321a276b243a672736263414321a27651424261a641 box17156_15_gram59_run0_eq (box17156_15_gram59_run32_eq)

def box17156_15_gram59 : Tree 12 := .close 49 0xa382a372a2818271a261732132a8a27682b5a1b4b2a4a164ba63a672a342b132a6718571a271b3a85197b1a6b2a4a1649163a6727162a64287a1a271ba617120a6727062b13270326031a3216321a276b243a672736263414321a27651424261a641
private theorem box17156_15_gram59_checked : box17156_15_gram59.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram59_run (by decide +kernel)

private def box17156_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram58_right.bind (run row17156Orientation.signs 2 0x63216310))).map Grid.toRows)
private def box17156_15_gram60_run0 : Option (Grid 12) := box17156_15_gram60_run0Rows.map Grid.ofRows
private theorem box17156_15_gram60_run0_eq : (box17156_15_gram58_right.bind (run row17156Orientation.signs 2 0x63216310)) = box17156_15_gram60_run0 := by decide +kernel

private theorem box17156_15_gram60_run : box17156_15_gram58_right.bind (run row17156Orientation.signs 2 0x63216310) = box17156_15_gram60_run0 :=
  box17156_15_gram60_run0_eq

def box17156_15_gram60 : Tree 12 := .close 2 0x63216310
private theorem box17156_15_gram60_checked : box17156_15_gram60.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram60_run (by decide +kernel)

def box17156_15_gram58 : Tree 12 := .split 3 0x634143213210 1 6 (-110729809733632) box17156_15_gram59 box17156_15_gram60
private theorem box17156_15_gram58_checked : box17156_15_gram58.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram57_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram58_run box17156_15_gram58_left_eq box17156_15_gram58_right_eq box17156_15_gram59_checked box17156_15_gram60_checked

private def box17156_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram57_right.bind (run row17156Orientation.signs 5 0x51427432402173203210))).map Grid.toRows)
private def box17156_15_gram61_run0 : Option (Grid 12) := box17156_15_gram61_run0Rows.map Grid.ofRows
private theorem box17156_15_gram61_run0_eq : (box17156_15_gram57_right.bind (run row17156Orientation.signs 5 0x51427432402173203210)) = box17156_15_gram61_run0 := by decide +kernel

private theorem box17156_15_gram61_run : box17156_15_gram57_right.bind (run row17156Orientation.signs 5 0x51427432402173203210) = box17156_15_gram61_run0 :=
  box17156_15_gram61_run0_eq

private def box17156_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram61_run0 0 0 1 6 (-110729809733632) false).map Grid.toRows)
private def box17156_15_gram61_left : Option (Grid 12) := box17156_15_gram61_leftRows.map Grid.ofRows
private theorem box17156_15_gram61_left_eq : splitChild? row17156Orientation.signs box17156_15_gram61_run0 0 0 1 6 (-110729809733632) false = box17156_15_gram61_left := by decide +kernel

private def box17156_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram61_run0 0 0 1 6 (-110729809733632) true).map Grid.toRows)
private def box17156_15_gram61_right : Option (Grid 12) := box17156_15_gram61_rightRows.map Grid.ofRows
private theorem box17156_15_gram61_right_eq : splitChild? row17156Orientation.signs box17156_15_gram61_run0 0 0 1 6 (-110729809733632) true = box17156_15_gram61_right := by decide +kernel

private def box17156_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram61_left.bind (run row17156Orientation.signs 9 0xa0b4b043b042ba61a672a271a27671647162))).map Grid.toRows)
private def box17156_15_gram62_run0 : Option (Grid 12) := box17156_15_gram62_run0Rows.map Grid.ofRows
private theorem box17156_15_gram62_run0_eq : (box17156_15_gram61_left.bind (run row17156Orientation.signs 9 0xa0b4b043b042ba61a672a271a27671647162)) = box17156_15_gram62_run0 := by decide +kernel

private theorem box17156_15_gram62_run : box17156_15_gram61_left.bind (run row17156Orientation.signs 9 0xa0b4b043b042ba61a672a271a27671647162) = box17156_15_gram62_run0 :=
  box17156_15_gram62_run0_eq

private def box17156_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram62_run0 0 0 1 2 (76309330290451) false).map Grid.toRows)
private def box17156_15_gram62_left : Option (Grid 12) := box17156_15_gram62_leftRows.map Grid.ofRows
private theorem box17156_15_gram62_left_eq : splitChild? row17156Orientation.signs box17156_15_gram62_run0 0 0 1 2 (76309330290451) false = box17156_15_gram62_left := by decide +kernel

private def box17156_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram62_run0 0 0 1 2 (76309330290451) true).map Grid.toRows)
private def box17156_15_gram62_right : Option (Grid 12) := box17156_15_gram62_rightRows.map Grid.ofRows
private theorem box17156_15_gram62_right_eq : splitChild? row17156Orientation.signs box17156_15_gram62_run0 0 0 1 2 (76309330290451) true = box17156_15_gram62_right := by decide +kernel

private def box17156_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram62_left.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a281a2719861a641a321a96082b5a1b4a164716498b3b2a3a382a672b132813286a182a1a271a6418521a321a021b3a874a6b1a682b5a1b4b2a4a16471648693a6729832b132a271ba61a641862185217421a321b1a682b5a1b4b2a4a164716485b3a672b13282a1a271a64174218230b3a8b1a6b2a4a164716480a3a672a271ba61a6417421a321a0217120b1a6a964a16471649243a672a042b1327032a2717421732194607120b2a4736471647064b24370525342743251325032a271634143214021732063203210))).map Grid.toRows)
private def box17156_15_gram63_run0 : Option (Grid 12) := box17156_15_gram63_run0Rows.map Grid.ofRows
private theorem box17156_15_gram63_run0_eq : (box17156_15_gram62_left.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a281a2719861a641a321a96082b5a1b4a164716498b3b2a3a382a672b132813286a182a1a271a6418521a321a021b3a874a6b1a682b5a1b4b2a4a16471648693a6729832b132a271ba61a641862185217421a321b1a682b5a1b4b2a4a164716485b3a672b13282a1a271a64174218230b3a8b1a6b2a4a164716480a3a672a271ba61a6417421a321a0217120b1a6a964a16471649243a672a042b1327032a2717421732194607120b2a4736471647064b24370525342743251325032a271634143214021732063203210)) = box17156_15_gram63_run0 := by decide +kernel

private def box17156_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram63_run0.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a281a2719861a641a321a96082b5a1b4a164716498b3b2a3a382a672b132813286a182a1a271a6418521a321a021b3a874a6b1a682b5a1b4b2a4a16471648693a6729832b132a271ba61a641862185217421a321b1a682b5a1b4b2a4a164716485b3a672b13282a1a271a64174218230b3a8b1a6b2a4a164716480a3a672a271ba61a6417421a321a021))).map Grid.toRows)
private def box17156_15_gram63_run32 : Option (Grid 12) := box17156_15_gram63_run32Rows.map Grid.ofRows
private theorem box17156_15_gram63_run32_eq : (box17156_15_gram63_run0.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a281a2719861a641a321a96082b5a1b4a164716498b3b2a3a382a672b132813286a182a1a271a6418521a321a021b3a874a6b1a682b5a1b4b2a4a16471648693a6729832b132a271ba61a641862185217421a321b1a682b5a1b4b2a4a164716485b3a672b13282a1a271a64174218230b3a8b1a6b2a4a164716480a3a672a271ba61a6417421a321a021)) = box17156_15_gram63_run32 := by decide +kernel

private def box17156_15_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram63_run32.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a281a2719861a641a321a96082b5a1b4a164716498b3b2a3a382a672b132813286a182a1a271a6418521a321a021b3a874a6b1a682b5a1b4b2a4a16471648693a6729832b132a271ba61))).map Grid.toRows)
private def box17156_15_gram63_run64 : Option (Grid 12) := box17156_15_gram63_run64Rows.map Grid.ofRows
private theorem box17156_15_gram63_run64_eq : (box17156_15_gram63_run32.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a281a2719861a641a321a96082b5a1b4a164716498b3b2a3a382a672b132813286a182a1a271a6418521a321a021b3a874a6b1a682b5a1b4b2a4a16471648693a6729832b132a271ba61)) = box17156_15_gram63_run64 := by decide +kernel

private def box17156_15_gram63_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram63_run64.bind (run row17156Orientation.signs 10 0xa983a96363a2a382a672a281a2719861a641a321))).map Grid.toRows)
private def box17156_15_gram63_run96 : Option (Grid 12) := box17156_15_gram63_run96Rows.map Grid.ofRows
private theorem box17156_15_gram63_run96_eq : (box17156_15_gram63_run64.bind (run row17156Orientation.signs 10 0xa983a96363a2a382a672a281a2719861a641a321)) = box17156_15_gram63_run96 := by decide +kernel

private theorem box17156_15_gram63_run : box17156_15_gram62_left.bind (run row17156Orientation.signs 106 0xa983a96363a2a382a672a281a2719861a641a321a96082b5a1b4a164716498b3b2a3a382a672b132813286a182a1a271a6418521a321a021b3a874a6b1a682b5a1b4b2a4a16471648693a6729832b132a271ba61a641862185217421a321b1a682b5a1b4b2a4a164716485b3a672b13282a1a271a64174218230b3a8b1a6b2a4a164716480a3a672a271ba61a6417421a321a0217120b1a6a964a16471649243a672a042b1327032a2717421732194607120b2a4736471647064b24370525342743251325032a271634143214021732063203210) = box17156_15_gram63_run96 :=
  run_from_eq row17156Orientation.signs 32 74 0xa983a96363a2a382a672a281a2719861a641a321a96082b5a1b4a164716498b3b2a3a382a672b132813286a182a1a271a6418521a321a021b3a874a6b1a682b5a1b4b2a4a16471648693a6729832b132a271ba61a641862185217421a321b1a682b5a1b4b2a4a164716485b3a672b13282a1a271a64174218230b3a8b1a6b2a4a164716480a3a672a271ba61a6417421a321a0217120b1a6a964a16471649243a672a042b1327032a2717421732194607120b2a4736471647064b24370525342743251325032a271634143214021732063203210 box17156_15_gram63_run0_eq (run_from_eq row17156Orientation.signs 32 42 0xa983a96363a2a382a672a281a2719861a641a321a96082b5a1b4a164716498b3b2a3a382a672b132813286a182a1a271a6418521a321a021b3a874a6b1a682b5a1b4b2a4a16471648693a6729832b132a271ba61a641862185217421a321b1a682b5a1b4b2a4a164716485b3a672b13282a1a271a64174218230b3a8b1a6b2a4a164716480a3a672a271ba61a6417421a321a021 box17156_15_gram63_run32_eq (run_from_eq row17156Orientation.signs 32 10 0xa983a96363a2a382a672a281a2719861a641a321a96082b5a1b4a164716498b3b2a3a382a672b132813286a182a1a271a6418521a321a021b3a874a6b1a682b5a1b4b2a4a16471648693a6729832b132a271ba61 box17156_15_gram63_run64_eq (box17156_15_gram63_run96_eq)))

def box17156_15_gram63 : Tree 12 := .close 106 0xa983a96363a2a382a672a281a2719861a641a321a96082b5a1b4a164716498b3b2a3a382a672b132813286a182a1a271a6418521a321a021b3a874a6b1a682b5a1b4b2a4a16471648693a6729832b132a271ba61a641862185217421a321b1a682b5a1b4b2a4a164716485b3a672b13282a1a271a64174218230b3a8b1a6b2a4a164716480a3a672a271ba61a6417421a321a0217120b1a6a964a16471649243a672a042b1327032a2717421732194607120b2a4736471647064b24370525342743251325032a271634143214021732063203210
private theorem box17156_15_gram63_checked : box17156_15_gram63.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram63_run (by decide +kernel)

private def box17156_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram62_right.bind (run row17156Orientation.signs 32 0x51a7519791a6a1b451b4b1a4a164a983a3827182a672813287a182a1a281a2719861a521a5b882b5a1b4b2a3a382b132813286a182a1a2718521a321b3a8b1a682b5a1b4b2a4a164a67282a198718571a271ba61a6418621a321b1a6a1b4a164a672b13287a182a1a271b1a6b2a4a1647164a6727432a271ba61a64173217120a1647164a6727432b1327032a271732186407120736471647064b243743254325132634182314321402173203210))).map Grid.toRows)
private def box17156_15_gram64_run0 : Option (Grid 12) := box17156_15_gram64_run0Rows.map Grid.ofRows
private theorem box17156_15_gram64_run0_eq : (box17156_15_gram62_right.bind (run row17156Orientation.signs 32 0x51a7519791a6a1b451b4b1a4a164a983a3827182a672813287a182a1a281a2719861a521a5b882b5a1b4b2a3a382b132813286a182a1a2718521a321b3a8b1a682b5a1b4b2a4a164a67282a198718571a271ba61a6418621a321b1a6a1b4a164a672b13287a182a1a271b1a6b2a4a1647164a6727432a271ba61a64173217120a1647164a6727432b1327032a271732186407120736471647064b243743254325132634182314321402173203210)) = box17156_15_gram64_run0 := by decide +kernel

private def box17156_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram64_run0.bind (run row17156Orientation.signs 32 0x51a7519791a6a1b451b4b1a4a164a983a3827182a672813287a182a1a281a2719861a521a5b882b5a1b4b2a3a382b132813286a182a1a2718521a321b3a8b1a682b5a1b4b2a4a164a67282a198718571a271ba61a6418621a321b1a6a1b4a164a672b13287a182a1a271b1a6b2a4))).map Grid.toRows)
private def box17156_15_gram64_run32 : Option (Grid 12) := box17156_15_gram64_run32Rows.map Grid.ofRows
private theorem box17156_15_gram64_run32_eq : (box17156_15_gram64_run0.bind (run row17156Orientation.signs 32 0x51a7519791a6a1b451b4b1a4a164a983a3827182a672813287a182a1a281a2719861a521a5b882b5a1b4b2a3a382b132813286a182a1a2718521a321b3a8b1a682b5a1b4b2a4a164a67282a198718571a271ba61a6418621a321b1a6a1b4a164a672b13287a182a1a271b1a6b2a4)) = box17156_15_gram64_run32 := by decide +kernel

private def box17156_15_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram64_run32.bind (run row17156Orientation.signs 23 0x51a7519791a6a1b451b4b1a4a164a983a3827182a672813287a182a1a281a2719861a521a5b882b5a1b4b2a3a382))).map Grid.toRows)
private def box17156_15_gram64_run64 : Option (Grid 12) := box17156_15_gram64_run64Rows.map Grid.ofRows
private theorem box17156_15_gram64_run64_eq : (box17156_15_gram64_run32.bind (run row17156Orientation.signs 23 0x51a7519791a6a1b451b4b1a4a164a983a3827182a672813287a182a1a281a2719861a521a5b882b5a1b4b2a3a382)) = box17156_15_gram64_run64 := by decide +kernel

private theorem box17156_15_gram64_run : box17156_15_gram62_right.bind (run row17156Orientation.signs 87 0x51a7519791a6a1b451b4b1a4a164a983a3827182a672813287a182a1a281a2719861a521a5b882b5a1b4b2a3a382b132813286a182a1a2718521a321b3a8b1a682b5a1b4b2a4a164a67282a198718571a271ba61a6418621a321b1a6a1b4a164a672b13287a182a1a271b1a6b2a4a1647164a6727432a271ba61a64173217120a1647164a6727432b1327032a271732186407120736471647064b243743254325132634182314321402173203210) = box17156_15_gram64_run64 :=
  run_from_eq row17156Orientation.signs 32 55 0x51a7519791a6a1b451b4b1a4a164a983a3827182a672813287a182a1a281a2719861a521a5b882b5a1b4b2a3a382b132813286a182a1a2718521a321b3a8b1a682b5a1b4b2a4a164a67282a198718571a271ba61a6418621a321b1a6a1b4a164a672b13287a182a1a271b1a6b2a4a1647164a6727432a271ba61a64173217120a1647164a6727432b1327032a271732186407120736471647064b243743254325132634182314321402173203210 box17156_15_gram64_run0_eq (run_from_eq row17156Orientation.signs 32 23 0x51a7519791a6a1b451b4b1a4a164a983a3827182a672813287a182a1a281a2719861a521a5b882b5a1b4b2a3a382b132813286a182a1a2718521a321b3a8b1a682b5a1b4b2a4a164a67282a198718571a271ba61a6418621a321b1a6a1b4a164a672b13287a182a1a271b1a6b2a4 box17156_15_gram64_run32_eq (box17156_15_gram64_run64_eq))

def box17156_15_gram64 : Tree 12 := .close 87 0x51a7519791a6a1b451b4b1a4a164a983a3827182a672813287a182a1a281a2719861a521a5b882b5a1b4b2a3a382b132813286a182a1a2718521a321b3a8b1a682b5a1b4b2a4a164a67282a198718571a271ba61a6418621a321b1a6a1b4a164a672b13287a182a1a271b1a6b2a4a1647164a6727432a271ba61a64173217120a1647164a6727432b1327032a271732186407120736471647064b243743254325132634182314321402173203210
private theorem box17156_15_gram64_checked : box17156_15_gram64.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram64_run (by decide +kernel)

def box17156_15_gram62 : Tree 12 := .split 9 0xa0b4b043b042ba61a672a271a27671647162 1 2 (76309330290451) box17156_15_gram63 box17156_15_gram64
private theorem box17156_15_gram62_checked : box17156_15_gram62.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram61_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram62_run box17156_15_gram62_left_eq box17156_15_gram62_right_eq box17156_15_gram63_checked box17156_15_gram64_checked

private def box17156_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram61_right.bind (run row17156Orientation.signs 32 0xa086a06486a386938073a672a372a07273627062a3429832863287a182a1a671a271426132616031216071206310a164827392639243a672736271627062a27143616031632171206310a2767164706474324061634160314321946073624261406163416310))).map Grid.toRows)
private def box17156_15_gram65_run0 : Option (Grid 12) := box17156_15_gram65_run0Rows.map Grid.ofRows
private theorem box17156_15_gram65_run0_eq : (box17156_15_gram61_right.bind (run row17156Orientation.signs 32 0xa086a06486a386938073a672a372a07273627062a3429832863287a182a1a671a271426132616031216071206310a164827392639243a672736271627062a27143616031632171206310a2767164706474324061634160314321946073624261406163416310)) = box17156_15_gram65_run0 := by decide +kernel

private def box17156_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram65_run0.bind (run row17156Orientation.signs 19 0xa086a06486a386938073a672a372a07273627062a3429832863287a182a1a671a27142613261))).map Grid.toRows)
private def box17156_15_gram65_run32 : Option (Grid 12) := box17156_15_gram65_run32Rows.map Grid.ofRows
private theorem box17156_15_gram65_run32_eq : (box17156_15_gram65_run0.bind (run row17156Orientation.signs 19 0xa086a06486a386938073a672a372a07273627062a3429832863287a182a1a671a27142613261)) = box17156_15_gram65_run32 := by decide +kernel

private theorem box17156_15_gram65_run : box17156_15_gram61_right.bind (run row17156Orientation.signs 51 0xa086a06486a386938073a672a372a07273627062a3429832863287a182a1a671a271426132616031216071206310a164827392639243a672736271627062a27143616031632171206310a2767164706474324061634160314321946073624261406163416310) = box17156_15_gram65_run32 :=
  run_from_eq row17156Orientation.signs 32 19 0xa086a06486a386938073a672a372a07273627062a3429832863287a182a1a671a271426132616031216071206310a164827392639243a672736271627062a27143616031632171206310a2767164706474324061634160314321946073624261406163416310 box17156_15_gram65_run0_eq (box17156_15_gram65_run32_eq)

def box17156_15_gram65 : Tree 12 := .close 51 0xa086a06486a386938073a672a372a07273627062a3429832863287a182a1a671a271426132616031216071206310a164827392639243a672736271627062a27143616031632171206310a2767164706474324061634160314321946073624261406163416310
private theorem box17156_15_gram65_checked : box17156_15_gram65.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram65_run (by decide +kernel)

def box17156_15_gram61 : Tree 12 := .split 5 0x51427432402173203210 1 6 (-110729809733632) box17156_15_gram62 box17156_15_gram65
private theorem box17156_15_gram61_checked : box17156_15_gram61.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram57_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram61_run box17156_15_gram61_left_eq box17156_15_gram61_right_eq box17156_15_gram62_checked box17156_15_gram65_checked

def box17156_15_gram57 : Tree 12 := .split 0 0x0 1 2 (69676050528044) box17156_15_gram58 box17156_15_gram61
private theorem box17156_15_gram57_checked : box17156_15_gram57.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram57_run box17156_15_gram57_left_eq box17156_15_gram57_right_eq box17156_15_gram58_checked box17156_15_gram61_checked

private def box17156_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram56_right.bind (run row17156Orientation.signs 6 0x312021633261634163216310))).map Grid.toRows)
private def box17156_15_gram66_run0 : Option (Grid 12) := box17156_15_gram66_run0Rows.map Grid.ofRows
private theorem box17156_15_gram66_run0_eq : (box17156_15_gram56_right.bind (run row17156Orientation.signs 6 0x312021633261634163216310)) = box17156_15_gram66_run0 := by decide +kernel

private theorem box17156_15_gram66_run : box17156_15_gram56_right.bind (run row17156Orientation.signs 6 0x312021633261634163216310) = box17156_15_gram66_run0 :=
  box17156_15_gram66_run0_eq

def box17156_15_gram66 : Tree 12 := .close 6 0x312021633261634163216310
private theorem box17156_15_gram66_checked : box17156_15_gram66.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram66_run (by decide +kernel)

def box17156_15_gram56 : Tree 12 := .split 2 0x43213210 1 6 (-99733248854098) box17156_15_gram57 box17156_15_gram66
private theorem box17156_15_gram56_checked : box17156_15_gram56.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram56_run box17156_15_gram56_left_eq box17156_15_gram56_right_eq box17156_15_gram57_checked box17156_15_gram66_checked

def box17156_15_gram50 : Tree 12 := .split 1 0xa641 1 2 (56409491003230) box17156_15_gram51 box17156_15_gram56
private theorem box17156_15_gram50_checked : box17156_15_gram50.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram50_run box17156_15_gram50_left_eq box17156_15_gram50_right_eq box17156_15_gram51_checked box17156_15_gram56_checked

private def box17156_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram49_right.bind (run row17156Orientation.signs 2 0x62a7a641))).map Grid.toRows)
private def box17156_15_gram67_run0 : Option (Grid 12) := box17156_15_gram67_run0Rows.map Grid.ofRows
private theorem box17156_15_gram67_run0_eq : (box17156_15_gram49_right.bind (run row17156Orientation.signs 2 0x62a7a641)) = box17156_15_gram67_run0 := by decide +kernel

private theorem box17156_15_gram67_run : box17156_15_gram49_right.bind (run row17156Orientation.signs 2 0x62a7a641) = box17156_15_gram67_run0 :=
  box17156_15_gram67_run0_eq

def box17156_15_gram67 : Tree 12 := .close 2 0x62a7a641
private theorem box17156_15_gram67_checked : box17156_15_gram67.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram67_run (by decide +kernel)

def box17156_15_gram49 : Tree 12 := .split 2 0x43104021 1 6 (-77740127095029) box17156_15_gram50 box17156_15_gram67
private theorem box17156_15_gram49_checked : box17156_15_gram49.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram49_run box17156_15_gram49_left_eq box17156_15_gram49_right_eq box17156_15_gram50_checked box17156_15_gram67_checked

private def box17156_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram48_right.bind (run row17156Orientation.signs 5 0x21303210514221303210))).map Grid.toRows)
private def box17156_15_gram68_run0 : Option (Grid 12) := box17156_15_gram68_run0Rows.map Grid.ofRows
private theorem box17156_15_gram68_run0_eq : (box17156_15_gram48_right.bind (run row17156Orientation.signs 5 0x21303210514221303210)) = box17156_15_gram68_run0 := by decide +kernel

private theorem box17156_15_gram68_run : box17156_15_gram48_right.bind (run row17156Orientation.signs 5 0x21303210514221303210) = box17156_15_gram68_run0 :=
  box17156_15_gram68_run0_eq

private def box17156_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram68_run0 0 0 1 6 (-77740127095029) false).map Grid.toRows)
private def box17156_15_gram68_left : Option (Grid 12) := box17156_15_gram68_leftRows.map Grid.ofRows
private theorem box17156_15_gram68_left_eq : splitChild? row17156Orientation.signs box17156_15_gram68_run0 0 0 1 6 (-77740127095029) false = box17156_15_gram68_left := by decide +kernel

private def box17156_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram68_run0 0 0 1 6 (-77740127095029) true).map Grid.toRows)
private def box17156_15_gram68_right : Option (Grid 12) := box17156_15_gram68_rightRows.map Grid.ofRows
private theorem box17156_15_gram68_right_eq : splitChild? row17156Orientation.signs box17156_15_gram68_run0 0 0 1 6 (-77740127095029) true = box17156_15_gram68_right := by decide +kernel

private def box17156_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram68_left.bind (run row17156Orientation.signs 6 0xa276a672a276a672a276a641))).map Grid.toRows)
private def box17156_15_gram69_run0 : Option (Grid 12) := box17156_15_gram69_run0Rows.map Grid.ofRows
private theorem box17156_15_gram69_run0_eq : (box17156_15_gram68_left.bind (run row17156Orientation.signs 6 0xa276a672a276a672a276a641)) = box17156_15_gram69_run0 := by decide +kernel

private theorem box17156_15_gram69_run : box17156_15_gram68_left.bind (run row17156Orientation.signs 6 0xa276a672a276a672a276a641) = box17156_15_gram69_run0 :=
  box17156_15_gram69_run0_eq

private def box17156_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram69_run0 0 0 1 6 (-99733248854098) false).map Grid.toRows)
private def box17156_15_gram69_left : Option (Grid 12) := box17156_15_gram69_leftRows.map Grid.ofRows
private theorem box17156_15_gram69_left_eq : splitChild? row17156Orientation.signs box17156_15_gram69_run0 0 0 1 6 (-99733248854098) false = box17156_15_gram69_left := by decide +kernel

private def box17156_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram69_run0 0 0 1 6 (-99733248854098) true).map Grid.toRows)
private def box17156_15_gram69_right : Option (Grid 12) := box17156_15_gram69_rightRows.map Grid.ofRows
private theorem box17156_15_gram69_right_eq : splitChild? row17156Orientation.signs box17156_15_gram69_run0 0 0 1 6 (-99733248854098) true = box17156_15_gram69_right := by decide +kernel

private theorem box17156_15_gram70_run : box17156_15_gram69_left.bind (run row17156Orientation.signs 0 0x0) = box17156_15_gram69_left :=
  run_from_zero row17156Orientation.signs 0 box17156_15_gram69_left

private def box17156_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram69_left 0 0 1 2 (96352273593052) false).map Grid.toRows)
private def box17156_15_gram70_left : Option (Grid 12) := box17156_15_gram70_leftRows.map Grid.ofRows
private theorem box17156_15_gram70_left_eq : splitChild? row17156Orientation.signs box17156_15_gram69_left 0 0 1 2 (96352273593052) false = box17156_15_gram70_left := by decide +kernel

private def box17156_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram69_left 0 0 1 2 (96352273593052) true).map Grid.toRows)
private def box17156_15_gram70_right : Option (Grid 12) := box17156_15_gram70_rightRows.map Grid.ofRows
private theorem box17156_15_gram70_right_eq : splitChild? row17156Orientation.signs box17156_15_gram69_left 0 0 1 2 (96352273593052) true = box17156_15_gram70_right := by decide +kernel

private def box17156_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram70_left.bind (run row17156Orientation.signs 5 0xb2435132432140213210))).map Grid.toRows)
private def box17156_15_gram71_run0 : Option (Grid 12) := box17156_15_gram71_run0Rows.map Grid.ofRows
private theorem box17156_15_gram71_run0_eq : (box17156_15_gram70_left.bind (run row17156Orientation.signs 5 0xb2435132432140213210)) = box17156_15_gram71_run0 := by decide +kernel

private theorem box17156_15_gram71_run : box17156_15_gram70_left.bind (run row17156Orientation.signs 5 0xb2435132432140213210) = box17156_15_gram71_run0 :=
  box17156_15_gram71_run0_eq

private def box17156_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram71_run0 0 0 1 6 (-110729809733632) false).map Grid.toRows)
private def box17156_15_gram71_left : Option (Grid 12) := box17156_15_gram71_leftRows.map Grid.ofRows
private theorem box17156_15_gram71_left_eq : splitChild? row17156Orientation.signs box17156_15_gram71_run0 0 0 1 6 (-110729809733632) false = box17156_15_gram71_left := by decide +kernel

private def box17156_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram71_run0 0 0 1 6 (-110729809733632) true).map Grid.toRows)
private def box17156_15_gram71_right : Option (Grid 12) := box17156_15_gram71_rightRows.map Grid.ofRows
private theorem box17156_15_gram71_right_eq : splitChild? row17156Orientation.signs box17156_15_gram71_run0 0 0 1 6 (-110729809733632) true = box17156_15_gram71_right := by decide +kernel

private def box17156_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram71_left.bind (run row17156Orientation.signs 12 0xb2a473a1ba61a321a164a672a27171647432736271626321))).map Grid.toRows)
private def box17156_15_gram72_run0 : Option (Grid 12) := box17156_15_gram72_run0Rows.map Grid.ofRows
private theorem box17156_15_gram72_run0_eq : (box17156_15_gram71_left.bind (run row17156Orientation.signs 12 0xb2a473a1ba61a321a164a672a27171647432736271626321)) = box17156_15_gram72_run0 := by decide +kernel

private theorem box17156_15_gram72_run : box17156_15_gram71_left.bind (run row17156Orientation.signs 12 0xb2a473a1ba61a321a164a672a27171647432736271626321) = box17156_15_gram72_run0 :=
  box17156_15_gram72_run0_eq

private def box17156_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram72_run0 0 0 1 2 (89647441822955) false).map Grid.toRows)
private def box17156_15_gram72_left : Option (Grid 12) := box17156_15_gram72_leftRows.map Grid.ofRows
private theorem box17156_15_gram72_left_eq : splitChild? row17156Orientation.signs box17156_15_gram72_run0 0 0 1 2 (89647441822955) false = box17156_15_gram72_left := by decide +kernel

private def box17156_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram72_run0 0 0 1 2 (89647441822955) true).map Grid.toRows)
private def box17156_15_gram72_right : Option (Grid 12) := box17156_15_gram72_rightRows.map Grid.ofRows
private theorem box17156_15_gram72_right_eq : splitChild? row17156Orientation.signs box17156_15_gram72_run0 0 0 1 2 (89647441822955) true = box17156_15_gram72_right := by decide +kernel

private def box17156_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram72_left.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a281a271a961a64173b963b9b7a891a782b5b975a1b4b6a4ba84a164b2a3a983a28384a2a3827382a6728762b132813287a182a1a281a271a641a321b960b7a8b3a8b1a682b5a1b4ba84a164b2a384a2a382a6728762b042b132813287a186a182a1a271a6418521a321b3a8b1a682b5a1b4b2a4a1648693a672b132813282a19871a271ba61a6418521a321b1a682b5a1b4b2a4a1649163a67263728432b13287a182a1a271ba61a64185217321b1a682b5b2a4a1647164a67282a1a2717461a6418621852174217120a1647164b243a67274325132703282a1a27182317321632143213210))).map Grid.toRows)
private def box17156_15_gram73_run0 : Option (Grid 12) := box17156_15_gram73_run0Rows.map Grid.ofRows
private theorem box17156_15_gram73_run0_eq : (box17156_15_gram72_left.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a281a271a961a64173b963b9b7a891a782b5b975a1b4b6a4ba84a164b2a3a983a28384a2a3827382a6728762b132813287a182a1a281a271a641a321b960b7a8b3a8b1a682b5a1b4ba84a164b2a384a2a382a6728762b042b132813287a186a182a1a271a6418521a321b3a8b1a682b5a1b4b2a4a1648693a672b132813282a19871a271ba61a6418521a321b1a682b5a1b4b2a4a1649163a67263728432b13287a182a1a271ba61a64185217321b1a682b5b2a4a1647164a67282a1a2717461a6418621852174217120a1647164b243a67274325132703282a1a27182317321632143213210)) = box17156_15_gram73_run0 := by decide +kernel

private def box17156_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram73_run0.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a281a271a961a64173b963b9b7a891a782b5b975a1b4b6a4ba84a164b2a3a983a28384a2a3827382a6728762b132813287a182a1a281a271a641a321b960b7a8b3a8b1a682b5a1b4ba84a164b2a384a2a382a6728762b042b132813287a186a182a1a271a6418521a321b3a8b1a682b5a1b4b2a4a1648693a672b132813282a19871a271ba61a6418521a321b1a682b5a1b4b2a4a1649163a67263728432b13287a182a1a271))).map Grid.toRows)
private def box17156_15_gram73_run32 : Option (Grid 12) := box17156_15_gram73_run32Rows.map Grid.ofRows
private theorem box17156_15_gram73_run32_eq : (box17156_15_gram73_run0.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a281a271a961a64173b963b9b7a891a782b5b975a1b4b6a4ba84a164b2a3a983a28384a2a3827382a6728762b132813287a182a1a281a271a641a321b960b7a8b3a8b1a682b5a1b4ba84a164b2a384a2a382a6728762b042b132813287a186a182a1a271a6418521a321b3a8b1a682b5a1b4b2a4a1648693a672b132813282a19871a271ba61a6418521a321b1a682b5a1b4b2a4a1649163a67263728432b13287a182a1a271)) = box17156_15_gram73_run32 := by decide +kernel

private def box17156_15_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram73_run32.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a281a271a961a64173b963b9b7a891a782b5b975a1b4b6a4ba84a164b2a3a983a28384a2a3827382a6728762b132813287a182a1a281a271a641a321b960b7a8b3a8b1a682b5a1b4ba84a164b2a384a2a382a6728762b042b132813287a186a182a1a271a641))).map Grid.toRows)
private def box17156_15_gram73_run64 : Option (Grid 12) := box17156_15_gram73_run64Rows.map Grid.ofRows
private theorem box17156_15_gram73_run64_eq : (box17156_15_gram73_run32.bind (run row17156Orientation.signs 32 0xa983a96363a2a382a672a372a281a271a961a64173b963b9b7a891a782b5b975a1b4b6a4ba84a164b2a3a983a28384a2a3827382a6728762b132813287a182a1a281a271a641a321b960b7a8b3a8b1a682b5a1b4ba84a164b2a384a2a382a6728762b042b132813287a186a182a1a271a641)) = box17156_15_gram73_run64 := by decide +kernel

private def box17156_15_gram73_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram73_run64.bind (run row17156Orientation.signs 25 0xa983a96363a2a382a672a372a281a271a961a64173b963b9b7a891a782b5b975a1b4b6a4ba84a164b2a3a983a28384a2a382))).map Grid.toRows)
private def box17156_15_gram73_run96 : Option (Grid 12) := box17156_15_gram73_run96Rows.map Grid.ofRows
private theorem box17156_15_gram73_run96_eq : (box17156_15_gram73_run64.bind (run row17156Orientation.signs 25 0xa983a96363a2a382a672a372a281a271a961a64173b963b9b7a891a782b5b975a1b4b6a4ba84a164b2a3a983a28384a2a382)) = box17156_15_gram73_run96 := by decide +kernel

private theorem box17156_15_gram73_run : box17156_15_gram72_left.bind (run row17156Orientation.signs 121 0xa983a96363a2a382a672a372a281a271a961a64173b963b9b7a891a782b5b975a1b4b6a4ba84a164b2a3a983a28384a2a3827382a6728762b132813287a182a1a281a271a641a321b960b7a8b3a8b1a682b5a1b4ba84a164b2a384a2a382a6728762b042b132813287a186a182a1a271a6418521a321b3a8b1a682b5a1b4b2a4a1648693a672b132813282a19871a271ba61a6418521a321b1a682b5a1b4b2a4a1649163a67263728432b13287a182a1a271ba61a64185217321b1a682b5b2a4a1647164a67282a1a2717461a6418621852174217120a1647164b243a67274325132703282a1a27182317321632143213210) = box17156_15_gram73_run96 :=
  run_from_eq row17156Orientation.signs 32 89 0xa983a96363a2a382a672a372a281a271a961a64173b963b9b7a891a782b5b975a1b4b6a4ba84a164b2a3a983a28384a2a3827382a6728762b132813287a182a1a281a271a641a321b960b7a8b3a8b1a682b5a1b4ba84a164b2a384a2a382a6728762b042b132813287a186a182a1a271a6418521a321b3a8b1a682b5a1b4b2a4a1648693a672b132813282a19871a271ba61a6418521a321b1a682b5a1b4b2a4a1649163a67263728432b13287a182a1a271ba61a64185217321b1a682b5b2a4a1647164a67282a1a2717461a6418621852174217120a1647164b243a67274325132703282a1a27182317321632143213210 box17156_15_gram73_run0_eq (run_from_eq row17156Orientation.signs 32 57 0xa983a96363a2a382a672a372a281a271a961a64173b963b9b7a891a782b5b975a1b4b6a4ba84a164b2a3a983a28384a2a3827382a6728762b132813287a182a1a281a271a641a321b960b7a8b3a8b1a682b5a1b4ba84a164b2a384a2a382a6728762b042b132813287a186a182a1a271a6418521a321b3a8b1a682b5a1b4b2a4a1648693a672b132813282a19871a271ba61a6418521a321b1a682b5a1b4b2a4a1649163a67263728432b13287a182a1a271 box17156_15_gram73_run32_eq (run_from_eq row17156Orientation.signs 32 25 0xa983a96363a2a382a672a372a281a271a961a64173b963b9b7a891a782b5b975a1b4b6a4ba84a164b2a3a983a28384a2a3827382a6728762b132813287a182a1a281a271a641a321b960b7a8b3a8b1a682b5a1b4ba84a164b2a384a2a382a6728762b042b132813287a186a182a1a271a641 box17156_15_gram73_run64_eq (box17156_15_gram73_run96_eq)))

def box17156_15_gram73 : Tree 12 := .close 121 0xa983a96363a2a382a672a372a281a271a961a64173b963b9b7a891a782b5b975a1b4b6a4ba84a164b2a3a983a28384a2a3827382a6728762b132813287a182a1a281a271a641a321b960b7a8b3a8b1a682b5a1b4ba84a164b2a384a2a382a6728762b042b132813287a186a182a1a271a6418521a321b3a8b1a682b5a1b4b2a4a1648693a672b132813282a19871a271ba61a6418521a321b1a682b5a1b4b2a4a1649163a67263728432b13287a182a1a271ba61a64185217321b1a682b5b2a4a1647164a67282a1a2717461a6418621852174217120a1647164b243a67274325132703282a1a27182317321632143213210
private theorem box17156_15_gram73_checked : box17156_15_gram73.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram73_run (by decide +kernel)

private def box17156_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram72_right.bind (run row17156Orientation.signs 32 0x61a88197918771868176a1b4a164869391636372b13287a186a1a671ba61986173219160a1b4b2a48693b26391637162b1428632b13282a1a271b26142618231632160213210))).map Grid.toRows)
private def box17156_15_gram74_run0 : Option (Grid 12) := box17156_15_gram74_run0Rows.map Grid.ofRows
private theorem box17156_15_gram74_run0_eq : (box17156_15_gram72_right.bind (run row17156Orientation.signs 32 0x61a88197918771868176a1b4a164869391636372b13287a186a1a671ba61986173219160a1b4b2a48693b26391637162b1428632b13282a1a271b26142618231632160213210)) = box17156_15_gram74_run0 := by decide +kernel

private def box17156_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram74_run0.bind (run row17156Orientation.signs 3 0x61a881979187))).map Grid.toRows)
private def box17156_15_gram74_run32 : Option (Grid 12) := box17156_15_gram74_run32Rows.map Grid.ofRows
private theorem box17156_15_gram74_run32_eq : (box17156_15_gram74_run0.bind (run row17156Orientation.signs 3 0x61a881979187)) = box17156_15_gram74_run32 := by decide +kernel

private theorem box17156_15_gram74_run : box17156_15_gram72_right.bind (run row17156Orientation.signs 35 0x61a88197918771868176a1b4a164869391636372b13287a186a1a671ba61986173219160a1b4b2a48693b26391637162b1428632b13282a1a271b26142618231632160213210) = box17156_15_gram74_run32 :=
  run_from_eq row17156Orientation.signs 32 3 0x61a88197918771868176a1b4a164869391636372b13287a186a1a671ba61986173219160a1b4b2a48693b26391637162b1428632b13282a1a271b26142618231632160213210 box17156_15_gram74_run0_eq (box17156_15_gram74_run32_eq)

def box17156_15_gram74 : Tree 12 := .close 35 0x61a88197918771868176a1b4a164869391636372b13287a186a1a671ba61986173219160a1b4b2a48693b26391637162b1428632b13282a1a271b26142618231632160213210
private theorem box17156_15_gram74_checked : box17156_15_gram74.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram74_run (by decide +kernel)

def box17156_15_gram72 : Tree 12 := .split 12 0xb2a473a1ba61a321a164a672a27171647432736271626321 1 2 (89647441822955) box17156_15_gram73 box17156_15_gram74
private theorem box17156_15_gram72_checked : box17156_15_gram72.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram71_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram72_run box17156_15_gram72_left_eq box17156_15_gram72_right_eq box17156_15_gram73_checked box17156_15_gram74_checked

private def box17156_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram71_right.bind (run row17156Orientation.signs 32 0xa27682b5a1b451b4b2a4b1a4a1647164b13282a1a671ba61a641852174a6b1a6a27682b5a1b4b2a4a1647164b13282a1a671a6418521712074a6a27682b5a1b4b2a4a1647164a672b132703282a1a64185217321712074a6a27682b5a1b4b2a4a1647064a672b13273a1a6418521a32174a6b1a6a276a1b4b2a4a1647164a672b13282a1a64174a6b1a6a276b2a4a164a672a641a276a16482b3a672a641b3a8a276b2a4a164a672ba61a641a321a276a164a672a641a276a164a672a276a672a276b164a672a641))).map Grid.toRows)
private def box17156_15_gram75_run0 : Option (Grid 12) := box17156_15_gram75_run0Rows.map Grid.ofRows
private theorem box17156_15_gram75_run0_eq : (box17156_15_gram71_right.bind (run row17156Orientation.signs 32 0xa27682b5a1b451b4b2a4b1a4a1647164b13282a1a671ba61a641852174a6b1a6a27682b5a1b4b2a4a1647164b13282a1a671a6418521712074a6a27682b5a1b4b2a4a1647164a672b132703282a1a64185217321712074a6a27682b5a1b4b2a4a1647064a672b13273a1a6418521a32174a6b1a6a276a1b4b2a4a1647164a672b13282a1a64174a6b1a6a276b2a4a164a672a641a276a16482b3a672a641b3a8a276b2a4a164a672ba61a641a321a276a164a672a641a276a164a672a276a672a276b164a672a641)) = box17156_15_gram75_run0 := by decide +kernel

private def box17156_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram75_run0.bind (run row17156Orientation.signs 32 0xa27682b5a1b451b4b2a4b1a4a1647164b13282a1a671ba61a641852174a6b1a6a27682b5a1b4b2a4a1647164b13282a1a671a6418521712074a6a27682b5a1b4b2a4a1647164a672b132703282a1a64185217321712074a6a27682b5a1b4b2a4a1647064a672b13273a1a6418521a32174a6b1a6a276a1b4b2a4a1647164a672b13282a1a64174a6))).map Grid.toRows)
private def box17156_15_gram75_run32 : Option (Grid 12) := box17156_15_gram75_run32Rows.map Grid.ofRows
private theorem box17156_15_gram75_run32_eq : (box17156_15_gram75_run0.bind (run row17156Orientation.signs 32 0xa27682b5a1b451b4b2a4b1a4a1647164b13282a1a671ba61a641852174a6b1a6a27682b5a1b4b2a4a1647164b13282a1a671a6418521712074a6a27682b5a1b4b2a4a1647164a672b132703282a1a64185217321712074a6a27682b5a1b4b2a4a1647064a672b13273a1a6418521a32174a6b1a6a276a1b4b2a4a1647164a672b13282a1a64174a6)) = box17156_15_gram75_run32 := by decide +kernel

private def box17156_15_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram75_run32.bind (run row17156Orientation.signs 32 0xa27682b5a1b451b4b2a4b1a4a1647164b13282a1a671ba61a641852174a6b1a6a27682b5a1b4b2a4a1647164b13282a1a671a6418521712074a6a27682b5a1b4b2a4a1647164a672))).map Grid.toRows)
private def box17156_15_gram75_run64 : Option (Grid 12) := box17156_15_gram75_run64Rows.map Grid.ofRows
private theorem box17156_15_gram75_run64_eq : (box17156_15_gram75_run32.bind (run row17156Orientation.signs 32 0xa27682b5a1b451b4b2a4b1a4a1647164b13282a1a671ba61a641852174a6b1a6a27682b5a1b4b2a4a1647164b13282a1a671a6418521712074a6a27682b5a1b4b2a4a1647164a672)) = box17156_15_gram75_run64 := by decide +kernel

private def box17156_15_gram75_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram75_run64.bind (run row17156Orientation.signs 4 0xa27682b5a1b451b4))).map Grid.toRows)
private def box17156_15_gram75_run96 : Option (Grid 12) := box17156_15_gram75_run96Rows.map Grid.ofRows
private theorem box17156_15_gram75_run96_eq : (box17156_15_gram75_run64.bind (run row17156Orientation.signs 4 0xa27682b5a1b451b4)) = box17156_15_gram75_run96 := by decide +kernel

private theorem box17156_15_gram75_run : box17156_15_gram71_right.bind (run row17156Orientation.signs 100 0xa27682b5a1b451b4b2a4b1a4a1647164b13282a1a671ba61a641852174a6b1a6a27682b5a1b4b2a4a1647164b13282a1a671a6418521712074a6a27682b5a1b4b2a4a1647164a672b132703282a1a64185217321712074a6a27682b5a1b4b2a4a1647064a672b13273a1a6418521a32174a6b1a6a276a1b4b2a4a1647164a672b13282a1a64174a6b1a6a276b2a4a164a672a641a276a16482b3a672a641b3a8a276b2a4a164a672ba61a641a321a276a164a672a641a276a164a672a276a672a276b164a672a641) = box17156_15_gram75_run96 :=
  run_from_eq row17156Orientation.signs 32 68 0xa27682b5a1b451b4b2a4b1a4a1647164b13282a1a671ba61a641852174a6b1a6a27682b5a1b4b2a4a1647164b13282a1a671a6418521712074a6a27682b5a1b4b2a4a1647164a672b132703282a1a64185217321712074a6a27682b5a1b4b2a4a1647064a672b13273a1a6418521a32174a6b1a6a276a1b4b2a4a1647164a672b13282a1a64174a6b1a6a276b2a4a164a672a641a276a16482b3a672a641b3a8a276b2a4a164a672ba61a641a321a276a164a672a641a276a164a672a276a672a276b164a672a641 box17156_15_gram75_run0_eq (run_from_eq row17156Orientation.signs 32 36 0xa27682b5a1b451b4b2a4b1a4a1647164b13282a1a671ba61a641852174a6b1a6a27682b5a1b4b2a4a1647164b13282a1a671a6418521712074a6a27682b5a1b4b2a4a1647164a672b132703282a1a64185217321712074a6a27682b5a1b4b2a4a1647064a672b13273a1a6418521a32174a6b1a6a276a1b4b2a4a1647164a672b13282a1a64174a6 box17156_15_gram75_run32_eq (run_from_eq row17156Orientation.signs 32 4 0xa27682b5a1b451b4b2a4b1a4a1647164b13282a1a671ba61a641852174a6b1a6a27682b5a1b4b2a4a1647164b13282a1a671a6418521712074a6a27682b5a1b4b2a4a1647164a672 box17156_15_gram75_run64_eq (box17156_15_gram75_run96_eq)))

private def box17156_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram75_run96 0 0 1 2 (89647441822955) false).map Grid.toRows)
private def box17156_15_gram75_left : Option (Grid 12) := box17156_15_gram75_leftRows.map Grid.ofRows
private theorem box17156_15_gram75_left_eq : splitChild? row17156Orientation.signs box17156_15_gram75_run96 0 0 1 2 (89647441822955) false = box17156_15_gram75_left := by decide +kernel

private def box17156_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram75_run96 0 0 1 2 (89647441822955) true).map Grid.toRows)
private def box17156_15_gram75_right : Option (Grid 12) := box17156_15_gram75_rightRows.map Grid.ofRows
private theorem box17156_15_gram75_right_eq : splitChild? row17156Orientation.signs box17156_15_gram75_run96 0 0 1 2 (89647441822955) true = box17156_15_gram75_right := by decide +kernel

private def box17156_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram75_left.bind (run row17156Orientation.signs 17 0x62a7a283a641a321a27682b5a1b4b2a4a164b243b132a671a6418521432171203210))).map Grid.toRows)
private def box17156_15_gram76_run0 : Option (Grid 12) := box17156_15_gram76_run0Rows.map Grid.ofRows
private theorem box17156_15_gram76_run0_eq : (box17156_15_gram75_left.bind (run row17156Orientation.signs 17 0x62a7a283a641a321a27682b5a1b4b2a4a164b243b132a671a6418521432171203210)) = box17156_15_gram76_run0 := by decide +kernel

private theorem box17156_15_gram76_run : box17156_15_gram75_left.bind (run row17156Orientation.signs 17 0x62a7a283a641a321a27682b5a1b4b2a4a164b243b132a671a6418521432171203210) = box17156_15_gram76_run0 :=
  box17156_15_gram76_run0_eq

def box17156_15_gram76 : Tree 12 := .close 17 0x62a7a283a641a321a27682b5a1b4b2a4a164b243b132a671a6418521432171203210
private theorem box17156_15_gram76_checked : box17156_15_gram76.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram75_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram76_run (by decide +kernel)

private def box17156_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram75_right.bind (run row17156Orientation.signs 8 0x10b8b1a4a164a671a1b4b13271203210))).map Grid.toRows)
private def box17156_15_gram77_run0 : Option (Grid 12) := box17156_15_gram77_run0Rows.map Grid.ofRows
private theorem box17156_15_gram77_run0_eq : (box17156_15_gram75_right.bind (run row17156Orientation.signs 8 0x10b8b1a4a164a671a1b4b13271203210)) = box17156_15_gram77_run0 := by decide +kernel

private theorem box17156_15_gram77_run : box17156_15_gram75_right.bind (run row17156Orientation.signs 8 0x10b8b1a4a164a671a1b4b13271203210) = box17156_15_gram77_run0 :=
  box17156_15_gram77_run0_eq

def box17156_15_gram77 : Tree 12 := .close 8 0x10b8b1a4a164a671a1b4b13271203210
private theorem box17156_15_gram77_checked : box17156_15_gram77.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram75_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram77_run (by decide +kernel)

def box17156_15_gram75 : Tree 12 := .split 100 0xa27682b5a1b451b4b2a4b1a4a1647164b13282a1a671ba61a641852174a6b1a6a27682b5a1b4b2a4a1647164b13282a1a671a6418521712074a6a27682b5a1b4b2a4a1647164a672b132703282a1a64185217321712074a6a27682b5a1b4b2a4a1647064a672b13273a1a6418521a32174a6b1a6a276a1b4b2a4a1647164a672b13282a1a64174a6b1a6a276b2a4a164a672a641a276a16482b3a672a641b3a8a276b2a4a164a672ba61a641a321a276a164a672a641a276a164a672a276a672a276b164a672a641 1 2 (89647441822955) box17156_15_gram76 box17156_15_gram77
private theorem box17156_15_gram75_checked : box17156_15_gram75.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram71_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram75_run box17156_15_gram75_left_eq box17156_15_gram75_right_eq box17156_15_gram76_checked box17156_15_gram77_checked

def box17156_15_gram71 : Tree 12 := .split 5 0xb2435132432140213210 1 6 (-110729809733632) box17156_15_gram72 box17156_15_gram75
private theorem box17156_15_gram71_checked : box17156_15_gram71.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram71_run box17156_15_gram71_left_eq box17156_15_gram71_right_eq box17156_15_gram72_checked box17156_15_gram75_checked

private def box17156_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram70_right.bind (run row17156Orientation.signs 32 0xb2a4a276a671a641a1b4a164b142b132a671ba61b2a4b2437432b132ba614321a271213071203210a1647032a6717321213073207120321071647064b2437432432140212130321073626321213042103210))).map Grid.toRows)
private def box17156_15_gram78_run0 : Option (Grid 12) := box17156_15_gram78_run0Rows.map Grid.ofRows
private theorem box17156_15_gram78_run0_eq : (box17156_15_gram70_right.bind (run row17156Orientation.signs 32 0xb2a4a276a671a641a1b4a164b142b132a671ba61b2a4b2437432b132ba614321a271213071203210a1647032a6717321213073207120321071647064b2437432432140212130321073626321213042103210)) = box17156_15_gram78_run0 := by decide +kernel

private def box17156_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram78_run0.bind (run row17156Orientation.signs 9 0xb2a4a276a671a641a1b4a164b142b132a671))).map Grid.toRows)
private def box17156_15_gram78_run32 : Option (Grid 12) := box17156_15_gram78_run32Rows.map Grid.ofRows
private theorem box17156_15_gram78_run32_eq : (box17156_15_gram78_run0.bind (run row17156Orientation.signs 9 0xb2a4a276a671a641a1b4a164b142b132a671)) = box17156_15_gram78_run32 := by decide +kernel

private theorem box17156_15_gram78_run : box17156_15_gram70_right.bind (run row17156Orientation.signs 41 0xb2a4a276a671a641a1b4a164b142b132a671ba61b2a4b2437432b132ba614321a271213071203210a1647032a6717321213073207120321071647064b2437432432140212130321073626321213042103210) = box17156_15_gram78_run32 :=
  run_from_eq row17156Orientation.signs 32 9 0xb2a4a276a671a641a1b4a164b142b132a671ba61b2a4b2437432b132ba614321a271213071203210a1647032a6717321213073207120321071647064b2437432432140212130321073626321213042103210 box17156_15_gram78_run0_eq (box17156_15_gram78_run32_eq)

private def box17156_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram78_run32 0 0 1 6 (-110729809733632) false).map Grid.toRows)
private def box17156_15_gram78_left : Option (Grid 12) := box17156_15_gram78_leftRows.map Grid.ofRows
private theorem box17156_15_gram78_left_eq : splitChild? row17156Orientation.signs box17156_15_gram78_run32 0 0 1 6 (-110729809733632) false = box17156_15_gram78_left := by decide +kernel

private def box17156_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram78_run32 0 0 1 6 (-110729809733632) true).map Grid.toRows)
private def box17156_15_gram78_right : Option (Grid 12) := box17156_15_gram78_rightRows.map Grid.ofRows
private theorem box17156_15_gram78_right_eq : splitChild? row17156Orientation.signs box17156_15_gram78_run32 0 0 1 6 (-110729809733632) true = box17156_15_gram78_right := by decide +kernel

private def box17156_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram78_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_15_gram79_run0 : Option (Grid 12) := box17156_15_gram79_run0Rows.map Grid.ofRows
private theorem box17156_15_gram79_run0_eq : (box17156_15_gram78_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_15_gram79_run0 := by decide +kernel

private theorem box17156_15_gram79_run : box17156_15_gram78_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_15_gram79_run0 :=
  box17156_15_gram79_run0_eq

def box17156_15_gram79 : Tree 12 := .close 1 0x6021
private theorem box17156_15_gram79_checked : box17156_15_gram79.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram78_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram79_run (by decide +kernel)

private def box17156_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram78_right.bind (run row17156Orientation.signs 10 0x10b8b1a4a164a671ba61a1b47164b142b132a671))).map Grid.toRows)
private def box17156_15_gram80_run0 : Option (Grid 12) := box17156_15_gram80_run0Rows.map Grid.ofRows
private theorem box17156_15_gram80_run0_eq : (box17156_15_gram78_right.bind (run row17156Orientation.signs 10 0x10b8b1a4a164a671ba61a1b47164b142b132a671)) = box17156_15_gram80_run0 := by decide +kernel

private theorem box17156_15_gram80_run : box17156_15_gram78_right.bind (run row17156Orientation.signs 10 0x10b8b1a4a164a671ba61a1b47164b142b132a671) = box17156_15_gram80_run0 :=
  box17156_15_gram80_run0_eq

def box17156_15_gram80 : Tree 12 := .close 10 0x10b8b1a4a164a671ba61a1b47164b142b132a671
private theorem box17156_15_gram80_checked : box17156_15_gram80.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram78_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram80_run (by decide +kernel)

def box17156_15_gram78 : Tree 12 := .split 41 0xb2a4a276a671a641a1b4a164b142b132a671ba61b2a4b2437432b132ba614321a271213071203210a1647032a6717321213073207120321071647064b2437432432140212130321073626321213042103210 1 6 (-110729809733632) box17156_15_gram79 box17156_15_gram80
private theorem box17156_15_gram78_checked : box17156_15_gram78.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram78_run box17156_15_gram78_left_eq box17156_15_gram78_right_eq box17156_15_gram79_checked box17156_15_gram80_checked

def box17156_15_gram70 : Tree 12 := .split 0 0x0 1 2 (96352273593052) box17156_15_gram71 box17156_15_gram78
private theorem box17156_15_gram70_checked : box17156_15_gram70.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram70_run box17156_15_gram70_left_eq box17156_15_gram70_right_eq box17156_15_gram71_checked box17156_15_gram78_checked

private def box17156_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram69_right.bind (run row17156Orientation.signs 16 0x10b8b1a4a164a672ba61b1a6a276a164a672a641a276a164a672a276a672a641))).map Grid.toRows)
private def box17156_15_gram81_run0 : Option (Grid 12) := box17156_15_gram81_run0Rows.map Grid.ofRows
private theorem box17156_15_gram81_run0_eq : (box17156_15_gram69_right.bind (run row17156Orientation.signs 16 0x10b8b1a4a164a672ba61b1a6a276a164a672a641a276a164a672a276a672a641)) = box17156_15_gram81_run0 := by decide +kernel

private theorem box17156_15_gram81_run : box17156_15_gram69_right.bind (run row17156Orientation.signs 16 0x10b8b1a4a164a672ba61b1a6a276a164a672a641a276a164a672a276a672a641) = box17156_15_gram81_run0 :=
  box17156_15_gram81_run0_eq

def box17156_15_gram81 : Tree 12 := .close 16 0x10b8b1a4a164a672ba61b1a6a276a164a672a641a276a164a672a276a672a641
private theorem box17156_15_gram81_checked : box17156_15_gram81.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram69_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram81_run (by decide +kernel)

def box17156_15_gram69 : Tree 12 := .split 6 0xa276a672a276a672a276a641 1 6 (-99733248854098) box17156_15_gram70 box17156_15_gram81
private theorem box17156_15_gram69_checked : box17156_15_gram69.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram69_run box17156_15_gram69_left_eq box17156_15_gram69_right_eq box17156_15_gram70_checked box17156_15_gram81_checked

private def box17156_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram68_right.bind (run row17156Orientation.signs 2 0x62a7a641))).map Grid.toRows)
private def box17156_15_gram82_run0 : Option (Grid 12) := box17156_15_gram82_run0Rows.map Grid.ofRows
private theorem box17156_15_gram82_run0_eq : (box17156_15_gram68_right.bind (run row17156Orientation.signs 2 0x62a7a641)) = box17156_15_gram82_run0 := by decide +kernel

private theorem box17156_15_gram82_run : box17156_15_gram68_right.bind (run row17156Orientation.signs 2 0x62a7a641) = box17156_15_gram82_run0 :=
  box17156_15_gram82_run0_eq

def box17156_15_gram82 : Tree 12 := .close 2 0x62a7a641
private theorem box17156_15_gram82_checked : box17156_15_gram82.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram82_run (by decide +kernel)

def box17156_15_gram68 : Tree 12 := .split 5 0x21303210514221303210 1 6 (-77740127095029) box17156_15_gram69 box17156_15_gram82
private theorem box17156_15_gram68_checked : box17156_15_gram68.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram68_run box17156_15_gram68_left_eq box17156_15_gram68_right_eq box17156_15_gram69_checked box17156_15_gram82_checked

def box17156_15_gram48 : Tree 12 := .split 1 0xb164 1 2 (82942610052858) box17156_15_gram49 box17156_15_gram68
theorem box17156_15_gram48_checked : box17156_15_gram48.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram48_run box17156_15_gram48_left_eq box17156_15_gram48_right_eq box17156_15_gram49_checked box17156_15_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

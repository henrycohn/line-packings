module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_14_gram469_run : box36647_14_gram468_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram468_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram468_left

private def box36647_14_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram468_left 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram469_left : Option (Grid 11) := box36647_14_gram469_leftRows.map Grid.ofRows
private theorem box36647_14_gram469_left_eq : splitChild? row36647Orientation.signs box36647_14_gram468_left 0 0 4 6 (-188337404563329) false = box36647_14_gram469_left := by decide +kernel

private def box36647_14_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram468_left 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram469_right : Option (Grid 11) := box36647_14_gram469_rightRows.map Grid.ofRows
private theorem box36647_14_gram469_right_eq : splitChild? row36647Orientation.signs box36647_14_gram468_left 0 0 4 6 (-188337404563329) true = box36647_14_gram469_right := by decide +kernel

private def box36647_14_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram469_left.bind (run row36647Orientation.signs 6 0x6194915482a6869498649564))).map Grid.toRows)
private def box36647_14_gram470_run0 : Option (Grid 11) := box36647_14_gram470_run0Rows.map Grid.ofRows
private theorem box36647_14_gram470_run0_eq : (box36647_14_gram469_left.bind (run row36647Orientation.signs 6 0x6194915482a6869498649564)) = box36647_14_gram470_run0 := by decide +kernel

private theorem box36647_14_gram470_run : box36647_14_gram469_left.bind (run row36647Orientation.signs 6 0x6194915482a6869498649564) = box36647_14_gram470_run0 :=
  box36647_14_gram470_run0_eq

private def box36647_14_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram470_run0 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram470_left : Option (Grid 11) := box36647_14_gram470_leftRows.map Grid.ofRows
private theorem box36647_14_gram470_left_eq : splitChild? row36647Orientation.signs box36647_14_gram470_run0 0 0 5 6 (139024183135517) false = box36647_14_gram470_left := by decide +kernel

private def box36647_14_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram470_run0 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram470_right : Option (Grid 11) := box36647_14_gram470_rightRows.map Grid.ofRows
private theorem box36647_14_gram470_right_eq : splitChild? row36647Orientation.signs box36647_14_gram470_run0 0 0 5 6 (139024183135517) true = box36647_14_gram470_right := by decide +kernel

private def box36647_14_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram470_left.bind (run row36647Orientation.signs 8 0x85a681a6865485a6865485a6865485a6865485a6a1658654615485a686a46194a9649154615221a6a465a2659564a0626052))).map Grid.toRows)
private def box36647_14_gram471_run0 : Option (Grid 11) := box36647_14_gram471_run0Rows.map Grid.ofRows
private theorem box36647_14_gram471_run0_eq : (box36647_14_gram470_left.bind (run row36647Orientation.signs 8 0x85a681a6865485a6865485a6865485a6865485a6a1658654615485a686a46194a9649154615221a6a465a2659564a0626052)) = box36647_14_gram471_run0 := by decide +kernel

private def box36647_14_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram471_run0.bind (run row36647Orientation.signs 8 0x85a681a6865485a6865485a6865485a6865485a6a1658654615485a686a46194a964))).map Grid.toRows)
private def box36647_14_gram471_run8 : Option (Grid 11) := box36647_14_gram471_run8Rows.map Grid.ofRows
private theorem box36647_14_gram471_run8_eq : (box36647_14_gram471_run0.bind (run row36647Orientation.signs 8 0x85a681a6865485a6865485a6865485a6865485a6a1658654615485a686a46194a964)) = box36647_14_gram471_run8 := by decide +kernel

private def box36647_14_gram471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram471_run8.bind (run row36647Orientation.signs 8 0x85a681a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_14_gram471_run16 : Option (Grid 11) := box36647_14_gram471_run16Rows.map Grid.ofRows
private theorem box36647_14_gram471_run16_eq : (box36647_14_gram471_run8.bind (run row36647Orientation.signs 8 0x85a681a6865485a6865485a6865485a68654)) = box36647_14_gram471_run16 := by decide +kernel

private def box36647_14_gram471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram471_run16.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_14_gram471_run24 : Option (Grid 11) := box36647_14_gram471_run24Rows.map Grid.ofRows
private theorem box36647_14_gram471_run24_eq : (box36647_14_gram471_run16.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_14_gram471_run24 := by decide +kernel

private theorem box36647_14_gram471_run : box36647_14_gram470_left.bind (run row36647Orientation.signs 25 0x85a681a6865485a6865485a6865485a6865485a6a1658654615485a686a46194a9649154615221a6a465a2659564a0626052) = box36647_14_gram471_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x85a681a6865485a6865485a6865485a6865485a6a1658654615485a686a46194a9649154615221a6a465a2659564a0626052 box36647_14_gram471_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x85a681a6865485a6865485a6865485a6865485a6a1658654615485a686a46194a964 box36647_14_gram471_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x85a681a6865485a6865485a6865485a68654 box36647_14_gram471_run16_eq (box36647_14_gram471_run24_eq)))

private def box36647_14_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram471_run24 0 0 4 5 (34233587601416) false).map Grid.toRows)
private def box36647_14_gram471_left : Option (Grid 11) := box36647_14_gram471_leftRows.map Grid.ofRows
private theorem box36647_14_gram471_left_eq : splitChild? row36647Orientation.signs box36647_14_gram471_run24 0 0 4 5 (34233587601416) false = box36647_14_gram471_left := by decide +kernel

private def box36647_14_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram471_run24 0 0 4 5 (34233587601416) true).map Grid.toRows)
private def box36647_14_gram471_right : Option (Grid 11) := box36647_14_gram471_rightRows.map Grid.ofRows
private theorem box36647_14_gram471_right_eq : splitChild? row36647Orientation.signs box36647_14_gram471_run24 0 0 4 5 (34233587601416) true = box36647_14_gram471_right := by decide +kernel

private def box36647_14_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram471_left.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041502185a6927687548654765492549154815421544051502143a885a681a67495a4654265a16521659564865461544251))).map Grid.toRows)
private def box36647_14_gram472_run0 : Option (Grid 11) := box36647_14_gram472_run0Rows.map Grid.ofRows
private theorem box36647_14_gram472_run0_eq : (box36647_14_gram471_left.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041502185a6927687548654765492549154815421544051502143a885a681a67495a4654265a16521659564865461544251)) = box36647_14_gram472_run0 := by decide +kernel

private def box36647_14_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram472_run0.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041502185a6927687548654765492549154815421544051502143a885a681a67495))).map Grid.toRows)
private def box36647_14_gram472_run8 : Option (Grid 11) := box36647_14_gram472_run8Rows.map Grid.ofRows
private theorem box36647_14_gram472_run8_eq : (box36647_14_gram472_run0.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041502185a6927687548654765492549154815421544051502143a885a681a67495)) = box36647_14_gram472_run8 := by decide +kernel

private def box36647_14_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram472_run8.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041502185a6927687548654765492549154))).map Grid.toRows)
private def box36647_14_gram472_run16 : Option (Grid 11) := box36647_14_gram472_run16Rows.map Grid.ofRows
private theorem box36647_14_gram472_run16_eq : (box36647_14_gram472_run8.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041502185a6927687548654765492549154)) = box36647_14_gram472_run16 := by decide +kernel

private def box36647_14_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram472_run16.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041))).map Grid.toRows)
private def box36647_14_gram472_run24 : Option (Grid 11) := box36647_14_gram472_run24Rows.map Grid.ofRows
private theorem box36647_14_gram472_run24_eq : (box36647_14_gram472_run16.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041)) = box36647_14_gram472_run24 := by decide +kernel

private def box36647_14_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram472_run24.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a650849854))).map Grid.toRows)
private def box36647_14_gram472_run32 : Option (Grid 11) := box36647_14_gram472_run32Rows.map Grid.ofRows
private theorem box36647_14_gram472_run32_eq : (box36647_14_gram472_run24.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a650849854)) = box36647_14_gram472_run32 := by decide +kernel

private def box36647_14_gram472_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram472_run32.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382))).map Grid.toRows)
private def box36647_14_gram472_run40 : Option (Grid 11) := box36647_14_gram472_run40Rows.map Grid.ofRows
private theorem box36647_14_gram472_run40_eq : (box36647_14_gram472_run32.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382)) = box36647_14_gram472_run40 := by decide +kernel

private def box36647_14_gram472_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram472_run40.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210))).map Grid.toRows)
private def box36647_14_gram472_run48 : Option (Grid 11) := box36647_14_gram472_run48Rows.map Grid.ofRows
private theorem box36647_14_gram472_run48_eq : (box36647_14_gram472_run40.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210)) = box36647_14_gram472_run48 := by decide +kernel

private def box36647_14_gram472_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram472_run48.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a3425342))).map Grid.toRows)
private def box36647_14_gram472_run56 : Option (Grid 11) := box36647_14_gram472_run56Rows.map Grid.ofRows
private theorem box36647_14_gram472_run56_eq : (box36647_14_gram472_run48.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a3425342)) = box36647_14_gram472_run56 := by decide +kernel

private def box36647_14_gram472_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram472_run56.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854))).map Grid.toRows)
private def box36647_14_gram472_run64 : Option (Grid 11) := box36647_14_gram472_run64Rows.map Grid.ofRows
private theorem box36647_14_gram472_run64_eq : (box36647_14_gram472_run56.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854)) = box36647_14_gram472_run64 := by decide +kernel

private def box36647_14_gram472_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram472_run64.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a1))).map Grid.toRows)
private def box36647_14_gram472_run72 : Option (Grid 11) := box36647_14_gram472_run72Rows.map Grid.ofRows
private theorem box36647_14_gram472_run72_eq : (box36647_14_gram472_run64.bind (run row36647Orientation.signs 8 0x432040a84085a06580655084325480545062605260a1)) = box36647_14_gram472_run72 := by decide +kernel

private def box36647_14_gram472_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram472_run72.bind (run row36647Orientation.signs 3 0x432040a84085))).map Grid.toRows)
private def box36647_14_gram472_run80 : Option (Grid 11) := box36647_14_gram472_run80Rows.map Grid.ofRows
private theorem box36647_14_gram472_run80_eq : (box36647_14_gram472_run72.bind (run row36647Orientation.signs 3 0x432040a84085)) = box36647_14_gram472_run80 := by decide +kernel

private theorem box36647_14_gram472_run : box36647_14_gram471_left.bind (run row36647Orientation.signs 83 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041502185a6927687548654765492549154815421544051502143a885a681a67495a4654265a16521659564865461544251) = box36647_14_gram472_run80 :=
  run_from_eq row36647Orientation.signs 8 75 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041502185a6927687548654765492549154815421544051502143a885a681a67495a4654265a16521659564865461544251 box36647_14_gram472_run0_eq (run_from_eq row36647Orientation.signs 8 67 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041502185a6927687548654765492549154815421544051502143a885a681a67495 box36647_14_gram472_run8_eq (run_from_eq row36647Orientation.signs 8 59 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041502185a6927687548654765492549154 box36647_14_gram472_run16_eq (run_from_eq row36647Orientation.signs 8 51 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041 box36647_14_gram472_run24_eq (run_from_eq row36647Orientation.signs 8 43 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a650849854 box36647_14_gram472_run32_eq (run_from_eq row36647Orientation.signs 8 35 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382 box36647_14_gram472_run40_eq (run_from_eq row36647Orientation.signs 8 27 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210 box36647_14_gram472_run48_eq (run_from_eq row36647Orientation.signs 8 19 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a3425342 box36647_14_gram472_run56_eq (run_from_eq row36647Orientation.signs 8 11 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854 box36647_14_gram472_run64_eq (run_from_eq row36647Orientation.signs 8 3 0x432040a84085a06580655084325480545062605260a1 box36647_14_gram472_run72_eq (box36647_14_gram472_run80_eq))))))))))

def box36647_14_gram472 : Tree 11 := .close 83 0x432040a84085a06580655084325480545062605260a14081405143a8a098539785a650849854865493548154a08343828542a342534290a14081a06150619041804132708210539785a682a686548154708393824382605280413270821085a682a65084985487548654815470834081a96140518041502185a6927687548654765492549154815421544051502143a885a681a67495a4654265a16521659564865461544251
private theorem box36647_14_gram472_checked : box36647_14_gram472.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram471_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram472_run (by decide +kernel)

private def box36647_14_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram471_right.bind (run row36647Orientation.signs 8 0x9041312082108041405150217465216598549154815461544251))).map Grid.toRows)
private def box36647_14_gram473_run0 : Option (Grid 11) := box36647_14_gram473_run0Rows.map Grid.ofRows
private theorem box36647_14_gram473_run0_eq : (box36647_14_gram471_right.bind (run row36647Orientation.signs 8 0x9041312082108041405150217465216598549154815461544251)) = box36647_14_gram473_run0 := by decide +kernel

private def box36647_14_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram473_run0.bind (run row36647Orientation.signs 5 0x90413120821080414051))).map Grid.toRows)
private def box36647_14_gram473_run8 : Option (Grid 11) := box36647_14_gram473_run8Rows.map Grid.ofRows
private theorem box36647_14_gram473_run8_eq : (box36647_14_gram473_run0.bind (run row36647Orientation.signs 5 0x90413120821080414051)) = box36647_14_gram473_run8 := by decide +kernel

private theorem box36647_14_gram473_run : box36647_14_gram471_right.bind (run row36647Orientation.signs 13 0x9041312082108041405150217465216598549154815461544251) = box36647_14_gram473_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x9041312082108041405150217465216598549154815461544251 box36647_14_gram473_run0_eq (box36647_14_gram473_run8_eq)

private def box36647_14_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram473_run8 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram473_left : Option (Grid 11) := box36647_14_gram473_leftRows.map Grid.ofRows
private theorem box36647_14_gram473_left_eq : splitChild? row36647Orientation.signs box36647_14_gram473_run8 0 0 4 6 (-194501557241806) false = box36647_14_gram473_left := by decide +kernel

private def box36647_14_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram473_run8 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram473_right : Option (Grid 11) := box36647_14_gram473_rightRows.map Grid.ofRows
private theorem box36647_14_gram473_right_eq : splitChild? row36647Orientation.signs box36647_14_gram473_run8 0 0 4 6 (-194501557241806) true = box36647_14_gram473_right := by decide +kernel

private def box36647_14_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram473_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a09890859854a083a34290a1a961a06143a885a6865491546052a361506185a642a6a465a1658694956463546154))).map Grid.toRows)
private def box36647_14_gram474_run0 : Option (Grid 11) := box36647_14_gram474_run0Rows.map Grid.ofRows
private theorem box36647_14_gram474_run0_eq : (box36647_14_gram473_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a09890859854a083a34290a1a961a06143a885a6865491546052a361506185a642a6a465a1658694956463546154)) = box36647_14_gram474_run0 := by decide +kernel

private def box36647_14_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram474_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a09890859854a083a34290a1a961a06143a885a6865491546052a3615061))).map Grid.toRows)
private def box36647_14_gram474_run8 : Option (Grid 11) := box36647_14_gram474_run8Rows.map Grid.ofRows
private theorem box36647_14_gram474_run8_eq : (box36647_14_gram474_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a09890859854a083a34290a1a961a06143a885a6865491546052a3615061)) = box36647_14_gram474_run8 := by decide +kernel

private def box36647_14_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram474_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a09890859854a083a34290a1a961))).map Grid.toRows)
private def box36647_14_gram474_run16 : Option (Grid 11) := box36647_14_gram474_run16Rows.map Grid.ofRows
private theorem box36647_14_gram474_run16_eq : (box36647_14_gram474_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a09890859854a083a34290a1a961)) = box36647_14_gram474_run16 := by decide +kernel

private def box36647_14_gram474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram474_run16.bind (run row36647Orientation.signs 2 0x21a0a120))).map Grid.toRows)
private def box36647_14_gram474_run24 : Option (Grid 11) := box36647_14_gram474_run24Rows.map Grid.ofRows
private theorem box36647_14_gram474_run24_eq : (box36647_14_gram474_run16.bind (run row36647Orientation.signs 2 0x21a0a120)) = box36647_14_gram474_run24 := by decide +kernel

private theorem box36647_14_gram474_run : box36647_14_gram473_left.bind (run row36647Orientation.signs 26 0x21a0a120a210a09890859854a083a34290a1a961a06143a885a6865491546052a361506185a642a6a465a1658694956463546154) = box36647_14_gram474_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x21a0a120a210a09890859854a083a34290a1a961a06143a885a6865491546052a361506185a642a6a465a1658694956463546154 box36647_14_gram474_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x21a0a120a210a09890859854a083a34290a1a961a06143a885a6865491546052a3615061 box36647_14_gram474_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x21a0a120a210a09890859854a083a34290a1a961 box36647_14_gram474_run16_eq (box36647_14_gram474_run24_eq)))

def box36647_14_gram474 : Tree 11 := .close 26 0x21a0a120a210a09890859854a083a34290a1a961a06143a885a6865491546052a361506185a642a6a465a1658694956463546154
private theorem box36647_14_gram474_checked : box36647_14_gram474.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram473_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram474_run (by decide +kernel)

private def box36647_14_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram473_right.bind (run row36647Orientation.signs 8 0x807370618041872082a992769854875476549254725481547154708360528742a96150614051502182a985a6927674954265a1652165956486546154))).map Grid.toRows)
private def box36647_14_gram475_run0 : Option (Grid 11) := box36647_14_gram475_run0Rows.map Grid.ofRows
private theorem box36647_14_gram475_run0_eq : (box36647_14_gram473_right.bind (run row36647Orientation.signs 8 0x807370618041872082a992769854875476549254725481547154708360528742a96150614051502182a985a6927674954265a1652165956486546154)) = box36647_14_gram475_run0 := by decide +kernel

private def box36647_14_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram475_run0.bind (run row36647Orientation.signs 8 0x807370618041872082a992769854875476549254725481547154708360528742a96150614051502182a985a6))).map Grid.toRows)
private def box36647_14_gram475_run8 : Option (Grid 11) := box36647_14_gram475_run8Rows.map Grid.ofRows
private theorem box36647_14_gram475_run8_eq : (box36647_14_gram475_run0.bind (run row36647Orientation.signs 8 0x807370618041872082a992769854875476549254725481547154708360528742a96150614051502182a985a6)) = box36647_14_gram475_run8 := by decide +kernel

private def box36647_14_gram475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram475_run8.bind (run row36647Orientation.signs 8 0x807370618041872082a9927698548754765492547254815471547083))).map Grid.toRows)
private def box36647_14_gram475_run16 : Option (Grid 11) := box36647_14_gram475_run16Rows.map Grid.ofRows
private theorem box36647_14_gram475_run16_eq : (box36647_14_gram475_run8.bind (run row36647Orientation.signs 8 0x807370618041872082a9927698548754765492547254815471547083)) = box36647_14_gram475_run16 := by decide +kernel

private def box36647_14_gram475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram475_run16.bind (run row36647Orientation.signs 6 0x807370618041872082a99276))).map Grid.toRows)
private def box36647_14_gram475_run24 : Option (Grid 11) := box36647_14_gram475_run24Rows.map Grid.ofRows
private theorem box36647_14_gram475_run24_eq : (box36647_14_gram475_run16.bind (run row36647Orientation.signs 6 0x807370618041872082a99276)) = box36647_14_gram475_run24 := by decide +kernel

private theorem box36647_14_gram475_run : box36647_14_gram473_right.bind (run row36647Orientation.signs 30 0x807370618041872082a992769854875476549254725481547154708360528742a96150614051502182a985a6927674954265a1652165956486546154) = box36647_14_gram475_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x807370618041872082a992769854875476549254725481547154708360528742a96150614051502182a985a6927674954265a1652165956486546154 box36647_14_gram475_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x807370618041872082a992769854875476549254725481547154708360528742a96150614051502182a985a6 box36647_14_gram475_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x807370618041872082a9927698548754765492547254815471547083 box36647_14_gram475_run16_eq (box36647_14_gram475_run24_eq)))

def box36647_14_gram475 : Tree 11 := .close 30 0x807370618041872082a992769854875476549254725481547154708360528742a96150614051502182a985a6927674954265a1652165956486546154
private theorem box36647_14_gram475_checked : box36647_14_gram475.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram473_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram475_run (by decide +kernel)

def box36647_14_gram473 : Tree 11 := .split 13 0x9041312082108041405150217465216598549154815461544251 4 6 (-194501557241806) box36647_14_gram474 box36647_14_gram475
private theorem box36647_14_gram473_checked : box36647_14_gram473.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram471_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram473_run box36647_14_gram473_left_eq box36647_14_gram473_right_eq box36647_14_gram474_checked box36647_14_gram475_checked

def box36647_14_gram471 : Tree 11 := .split 25 0x85a681a6865485a6865485a6865485a6865485a6a1658654615485a686a46194a9649154615221a6a465a2659564a0626052 4 5 (34233587601416) box36647_14_gram472 box36647_14_gram473
private theorem box36647_14_gram471_checked : box36647_14_gram471.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram470_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram471_run box36647_14_gram471_left_eq box36647_14_gram471_right_eq box36647_14_gram472_checked box36647_14_gram473_checked

private def box36647_14_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram470_right.bind (run row36647Orientation.signs 8 0x85a621658672a062615282a921a66194a96498549254915485a69276a465a2654265956476526052))).map Grid.toRows)
private def box36647_14_gram476_run0 : Option (Grid 11) := box36647_14_gram476_run0Rows.map Grid.ofRows
private theorem box36647_14_gram476_run0_eq : (box36647_14_gram470_right.bind (run row36647Orientation.signs 8 0x85a621658672a062615282a921a66194a96498549254915485a69276a465a2654265956476526052)) = box36647_14_gram476_run0 := by decide +kernel

private def box36647_14_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram476_run0.bind (run row36647Orientation.signs 8 0x85a621658672a062615282a921a66194a964985492549154))).map Grid.toRows)
private def box36647_14_gram476_run8 : Option (Grid 11) := box36647_14_gram476_run8Rows.map Grid.ofRows
private theorem box36647_14_gram476_run8_eq : (box36647_14_gram476_run0.bind (run row36647Orientation.signs 8 0x85a621658672a062615282a921a66194a964985492549154)) = box36647_14_gram476_run8 := by decide +kernel

private def box36647_14_gram476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram476_run8.bind (run row36647Orientation.signs 4 0x85a621658672a062))).map Grid.toRows)
private def box36647_14_gram476_run16 : Option (Grid 11) := box36647_14_gram476_run16Rows.map Grid.ofRows
private theorem box36647_14_gram476_run16_eq : (box36647_14_gram476_run8.bind (run row36647Orientation.signs 4 0x85a621658672a062)) = box36647_14_gram476_run16 := by decide +kernel

private theorem box36647_14_gram476_run : box36647_14_gram470_right.bind (run row36647Orientation.signs 20 0x85a621658672a062615282a921a66194a96498549254915485a69276a465a2654265956476526052) = box36647_14_gram476_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x85a621658672a062615282a921a66194a96498549254915485a69276a465a2654265956476526052 box36647_14_gram476_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x85a621658672a062615282a921a66194a964985492549154 box36647_14_gram476_run8_eq (box36647_14_gram476_run16_eq))

private def box36647_14_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram476_run16 0 0 4 5 (34233587601416) false).map Grid.toRows)
private def box36647_14_gram476_left : Option (Grid 11) := box36647_14_gram476_leftRows.map Grid.ofRows
private theorem box36647_14_gram476_left_eq : splitChild? row36647Orientation.signs box36647_14_gram476_run16 0 0 4 5 (34233587601416) false = box36647_14_gram476_left := by decide +kernel

private def box36647_14_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram476_run16 0 0 4 5 (34233587601416) true).map Grid.toRows)
private def box36647_14_gram476_right : Option (Grid 11) := box36647_14_gram476_rightRows.map Grid.ofRows
private theorem box36647_14_gram476_right_eq : splitChild? row36647Orientation.signs box36647_14_gram476_run16 0 0 4 5 (34233587601416) true = box36647_14_gram476_right := by decide +kernel

private def box36647_14_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram476_left.bind (run row36647Orientation.signs 8 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061405181a985a686546052a961506185a6a165985486549254915461546052506185a6a465426561949564865491546154))).map Grid.toRows)
private def box36647_14_gram477_run0 : Option (Grid 11) := box36647_14_gram477_run0Rows.map Grid.ofRows
private theorem box36647_14_gram477_run0_eq : (box36647_14_gram476_left.bind (run row36647Orientation.signs 8 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061405181a985a686546052a961506185a6a165985486549254915461546052506185a6a465426561949564865491546154)) = box36647_14_gram477_run0 := by decide +kernel

private def box36647_14_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram477_run0.bind (run row36647Orientation.signs 8 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061405181a985a686546052a961506185a6a1659854865492549154615460525061))).map Grid.toRows)
private def box36647_14_gram477_run8 : Option (Grid 11) := box36647_14_gram477_run8Rows.map Grid.ofRows
private theorem box36647_14_gram477_run8_eq : (box36647_14_gram477_run0.bind (run row36647Orientation.signs 8 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061405181a985a686546052a961506185a6a1659854865492549154615460525061)) = box36647_14_gram477_run8 := by decide +kernel

private def box36647_14_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram477_run8.bind (run row36647Orientation.signs 8 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061405181a985a686546052a961506185a6))).map Grid.toRows)
private def box36647_14_gram477_run16 : Option (Grid 11) := box36647_14_gram477_run16Rows.map Grid.ofRows
private theorem box36647_14_gram477_run16_eq : (box36647_14_gram477_run8.bind (run row36647Orientation.signs 8 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061405181a985a686546052a961506185a6)) = box36647_14_gram477_run16 := by decide +kernel

private def box36647_14_gram477_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram477_run16.bind (run row36647Orientation.signs 8 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061))).map Grid.toRows)
private def box36647_14_gram477_run24 : Option (Grid 11) := box36647_14_gram477_run24Rows.map Grid.ofRows
private theorem box36647_14_gram477_run24_eq : (box36647_14_gram477_run16.bind (run row36647Orientation.signs 8 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061)) = box36647_14_gram477_run24 := by decide +kernel

private def box36647_14_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram477_run24.bind (run row36647Orientation.signs 8 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6))).map Grid.toRows)
private def box36647_14_gram477_run32 : Option (Grid 11) := box36647_14_gram477_run32Rows.map Grid.ofRows
private theorem box36647_14_gram477_run32_eq : (box36647_14_gram477_run24.bind (run row36647Orientation.signs 8 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6)) = box36647_14_gram477_run32 := by decide +kernel

private def box36647_14_gram477_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram477_run32.bind (run row36647Orientation.signs 8 0x40a8a0614051605240815061504181206052408180415041812082a99854408180418120))).map Grid.toRows)
private def box36647_14_gram477_run40 : Option (Grid 11) := box36647_14_gram477_run40Rows.map Grid.ofRows
private theorem box36647_14_gram477_run40_eq : (box36647_14_gram477_run32.bind (run row36647Orientation.signs 8 0x40a8a0614051605240815061504181206052408180415041812082a99854408180418120)) = box36647_14_gram477_run40 := by decide +kernel

private def box36647_14_gram477_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram477_run40.bind (run row36647Orientation.signs 8 0x40a8a06140516052408150615041812060524081))).map Grid.toRows)
private def box36647_14_gram477_run48 : Option (Grid 11) := box36647_14_gram477_run48Rows.map Grid.ofRows
private theorem box36647_14_gram477_run48_eq : (box36647_14_gram477_run40.bind (run row36647Orientation.signs 8 0x40a8a06140516052408150615041812060524081)) = box36647_14_gram477_run48 := by decide +kernel

private def box36647_14_gram477_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram477_run48.bind (run row36647Orientation.signs 2 0x40a8a061))).map Grid.toRows)
private def box36647_14_gram477_run56 : Option (Grid 11) := box36647_14_gram477_run56Rows.map Grid.ofRows
private theorem box36647_14_gram477_run56_eq : (box36647_14_gram477_run48.bind (run row36647Orientation.signs 2 0x40a8a061)) = box36647_14_gram477_run56 := by decide +kernel

private theorem box36647_14_gram477_run : box36647_14_gram476_left.bind (run row36647Orientation.signs 58 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061405181a985a686546052a961506185a6a165985486549254915461546052506185a6a465426561949564865491546154) = box36647_14_gram477_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061405181a985a686546052a961506185a6a165985486549254915461546052506185a6a465426561949564865491546154 box36647_14_gram477_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061405181a985a686546052a961506185a6a1659854865492549154615460525061 box36647_14_gram477_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061405181a985a686546052a961506185a6 box36647_14_gram477_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061 box36647_14_gram477_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6 box36647_14_gram477_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x40a8a0614051605240815061504181206052408180415041812082a99854408180418120 box36647_14_gram477_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x40a8a06140516052408150615041812060524081 box36647_14_gram477_run48_eq (box36647_14_gram477_run56_eq)))))))

def box36647_14_gram477 : Tree 11 := .close 58 0x40a8a0614051605240815061504181206052408180415041812082a9985440818041812082a985a6985486548041812082a985a6985486544051804185a6865481545061405181a985a686546052a961506185a6a165985486549254915461546052506185a6a465426561949564865491546154
private theorem box36647_14_gram477_checked : box36647_14_gram477.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram476_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram477_run (by decide +kernel)

private def box36647_14_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram476_right.bind (run row36647Orientation.signs 8 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061405185a9a165985461526052a961506185a981a9a16592549154615421546152a961a465426561949564915421544251))).map Grid.toRows)
private def box36647_14_gram478_run0 : Option (Grid 11) := box36647_14_gram478_run0Rows.map Grid.ofRows
private theorem box36647_14_gram478_run0_eq : (box36647_14_gram476_right.bind (run row36647Orientation.signs 8 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061405185a9a165985461526052a961506185a981a9a16592549154615421546152a961a465426561949564915421544251)) = box36647_14_gram478_run0 := by decide +kernel

private def box36647_14_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram478_run0.bind (run row36647Orientation.signs 8 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061405185a9a165985461526052a961506185a981a9a16592549154615421546152))).map Grid.toRows)
private def box36647_14_gram478_run8 : Option (Grid 11) := box36647_14_gram478_run8Rows.map Grid.ofRows
private theorem box36647_14_gram478_run8_eq : (box36647_14_gram478_run0.bind (run row36647Orientation.signs 8 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061405185a9a165985461526052a961506185a981a9a16592549154615421546152)) = box36647_14_gram478_run8 := by decide +kernel

private def box36647_14_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram478_run8.bind (run row36647Orientation.signs 8 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061405185a9a165985461526052a9615061))).map Grid.toRows)
private def box36647_14_gram478_run16 : Option (Grid 11) := box36647_14_gram478_run16Rows.map Grid.ofRows
private theorem box36647_14_gram478_run16_eq : (box36647_14_gram478_run8.bind (run row36647Orientation.signs 8 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061405185a9a165985461526052a9615061)) = box36647_14_gram478_run16 := by decide +kernel

private def box36647_14_gram478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram478_run16.bind (run row36647Orientation.signs 8 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061))).map Grid.toRows)
private def box36647_14_gram478_run24 : Option (Grid 11) := box36647_14_gram478_run24Rows.map Grid.ofRows
private theorem box36647_14_gram478_run24_eq : (box36647_14_gram478_run16.bind (run row36647Orientation.signs 8 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061)) = box36647_14_gram478_run24 := by decide +kernel

private def box36647_14_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram478_run24.bind (run row36647Orientation.signs 8 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a99854815440815061))).map Grid.toRows)
private def box36647_14_gram478_run32 : Option (Grid 11) := box36647_14_gram478_run32Rows.map Grid.ofRows
private theorem box36647_14_gram478_run32_eq : (box36647_14_gram478_run24.bind (run row36647Orientation.signs 8 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a99854815440815061)) = box36647_14_gram478_run32 := by decide +kernel

private def box36647_14_gram478_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram478_run32.bind (run row36647Orientation.signs 8 0x5042504140a840854081a061506180415041812060524081405180415041812040815061804181206052))).map Grid.toRows)
private def box36647_14_gram478_run40 : Option (Grid 11) := box36647_14_gram478_run40Rows.map Grid.ofRows
private theorem box36647_14_gram478_run40_eq : (box36647_14_gram478_run32.bind (run row36647Orientation.signs 8 0x5042504140a840854081a061506180415041812060524081405180415041812040815061804181206052)) = box36647_14_gram478_run40 := by decide +kernel

private def box36647_14_gram478_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram478_run40.bind (run row36647Orientation.signs 8 0x5042504140a840854081a0615061804150418120605240814051))).map Grid.toRows)
private def box36647_14_gram478_run48 : Option (Grid 11) := box36647_14_gram478_run48Rows.map Grid.ofRows
private theorem box36647_14_gram478_run48_eq : (box36647_14_gram478_run40.bind (run row36647Orientation.signs 8 0x5042504140a840854081a0615061804150418120605240814051)) = box36647_14_gram478_run48 := by decide +kernel

private def box36647_14_gram478_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram478_run48.bind (run row36647Orientation.signs 5 0x5042504140a840854081))).map Grid.toRows)
private def box36647_14_gram478_run56 : Option (Grid 11) := box36647_14_gram478_run56Rows.map Grid.ofRows
private theorem box36647_14_gram478_run56_eq : (box36647_14_gram478_run48.bind (run row36647Orientation.signs 5 0x5042504140a840854081)) = box36647_14_gram478_run56 := by decide +kernel

private theorem box36647_14_gram478_run : box36647_14_gram476_right.bind (run row36647Orientation.signs 61 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061405185a9a165985461526052a961506185a981a9a16592549154615421546152a961a465426561949564915421544251) = box36647_14_gram478_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061405185a9a165985461526052a961506185a981a9a16592549154615421546152a961a465426561949564915421544251 box36647_14_gram478_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061405185a9a165985461526052a961506185a981a9a16592549154615421546152 box36647_14_gram478_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061405185a9a165985461526052a9615061 box36647_14_gram478_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061 box36647_14_gram478_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a99854815440815061 box36647_14_gram478_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x5042504140a840854081a061506180415041812060524081405180415041812040815061804181206052 box36647_14_gram478_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x5042504140a840854081a0615061804150418120605240814051 box36647_14_gram478_run48_eq (box36647_14_gram478_run56_eq)))))))

def box36647_14_gram478 : Tree 11 := .close 61 0x5042504140a840854081a06150618041504181206052408140518041504181204081506180418120605240518041504182a998548154408150614051804185a9985481546052a9615061405185a9a165985461526052a961506185a981a9a16592549154615421546152a961a465426561949564915421544251
private theorem box36647_14_gram478_checked : box36647_14_gram478.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram476_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram478_run (by decide +kernel)

def box36647_14_gram476 : Tree 11 := .split 20 0x85a621658672a062615282a921a66194a96498549254915485a69276a465a2654265956476526052 4 5 (34233587601416) box36647_14_gram477 box36647_14_gram478
private theorem box36647_14_gram476_checked : box36647_14_gram476.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram470_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram476_run box36647_14_gram476_left_eq box36647_14_gram476_right_eq box36647_14_gram477_checked box36647_14_gram478_checked

def box36647_14_gram470 : Tree 11 := .split 6 0x6194915482a6869498649564 5 6 (139024183135517) box36647_14_gram471 box36647_14_gram476
private theorem box36647_14_gram470_checked : box36647_14_gram470.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram469_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram470_run box36647_14_gram470_left_eq box36647_14_gram470_right_eq box36647_14_gram471_checked box36647_14_gram476_checked

private def box36647_14_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram469_right.bind (run row36647Orientation.signs 8 0x9041a052405150212165615421a661949154a96498649564))).map Grid.toRows)
private def box36647_14_gram479_run0 : Option (Grid 11) := box36647_14_gram479_run0Rows.map Grid.ofRows
private theorem box36647_14_gram479_run0_eq : (box36647_14_gram469_right.bind (run row36647Orientation.signs 8 0x9041a052405150212165615421a661949154a96498649564)) = box36647_14_gram479_run0 := by decide +kernel

private def box36647_14_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram479_run0.bind (run row36647Orientation.signs 4 0x9041a05240515021))).map Grid.toRows)
private def box36647_14_gram479_run8 : Option (Grid 11) := box36647_14_gram479_run8Rows.map Grid.ofRows
private theorem box36647_14_gram479_run8_eq : (box36647_14_gram479_run0.bind (run row36647Orientation.signs 4 0x9041a05240515021)) = box36647_14_gram479_run8 := by decide +kernel

private theorem box36647_14_gram479_run : box36647_14_gram469_right.bind (run row36647Orientation.signs 12 0x9041a052405150212165615421a661949154a96498649564) = box36647_14_gram479_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x9041a052405150212165615421a661949154a96498649564 box36647_14_gram479_run0_eq (box36647_14_gram479_run8_eq)

private def box36647_14_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram479_run8 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram479_left : Option (Grid 11) := box36647_14_gram479_leftRows.map Grid.ofRows
private theorem box36647_14_gram479_left_eq : splitChild? row36647Orientation.signs box36647_14_gram479_run8 0 0 5 6 (139024183135517) false = box36647_14_gram479_left := by decide +kernel

private def box36647_14_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram479_run8 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram479_right : Option (Grid 11) := box36647_14_gram479_rightRows.map Grid.ofRows
private theorem box36647_14_gram479_right_eq : splitChild? row36647Orientation.signs box36647_14_gram479_run8 0 0 5 6 (139024183135517) true = box36647_14_gram479_right := by decide +kernel

private def box36647_14_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram479_left.bind (run row36647Orientation.signs 8 0x85a681a686546052506185a6865460525061405185a686546052506185a686546052506185a66052506186a4a465a2654265a16561546152))).map Grid.toRows)
private def box36647_14_gram480_run0 : Option (Grid 11) := box36647_14_gram480_run0Rows.map Grid.ofRows
private theorem box36647_14_gram480_run0_eq : (box36647_14_gram479_left.bind (run row36647Orientation.signs 8 0x85a681a686546052506185a6865460525061405185a686546052506185a686546052506185a66052506186a4a465a2654265a16561546152)) = box36647_14_gram480_run0 := by decide +kernel

private def box36647_14_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram480_run0.bind (run row36647Orientation.signs 8 0x85a681a686546052506185a6865460525061405185a686546052506185a686546052506185a66052))).map Grid.toRows)
private def box36647_14_gram480_run8 : Option (Grid 11) := box36647_14_gram480_run8Rows.map Grid.ofRows
private theorem box36647_14_gram480_run8_eq : (box36647_14_gram480_run0.bind (run row36647Orientation.signs 8 0x85a681a686546052506185a6865460525061405185a686546052506185a686546052506185a66052)) = box36647_14_gram480_run8 := by decide +kernel

private def box36647_14_gram480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram480_run8.bind (run row36647Orientation.signs 8 0x85a681a686546052506185a6865460525061405185a68654))).map Grid.toRows)
private def box36647_14_gram480_run16 : Option (Grid 11) := box36647_14_gram480_run16Rows.map Grid.ofRows
private theorem box36647_14_gram480_run16_eq : (box36647_14_gram480_run8.bind (run row36647Orientation.signs 8 0x85a681a686546052506185a6865460525061405185a68654)) = box36647_14_gram480_run16 := by decide +kernel

private def box36647_14_gram480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram480_run16.bind (run row36647Orientation.signs 4 0x85a681a686546052))).map Grid.toRows)
private def box36647_14_gram480_run24 : Option (Grid 11) := box36647_14_gram480_run24Rows.map Grid.ofRows
private theorem box36647_14_gram480_run24_eq : (box36647_14_gram480_run16.bind (run row36647Orientation.signs 4 0x85a681a686546052)) = box36647_14_gram480_run24 := by decide +kernel

private theorem box36647_14_gram480_run : box36647_14_gram479_left.bind (run row36647Orientation.signs 28 0x85a681a686546052506185a6865460525061405185a686546052506185a686546052506185a66052506186a4a465a2654265a16561546152) = box36647_14_gram480_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x85a681a686546052506185a6865460525061405185a686546052506185a686546052506185a66052506186a4a465a2654265a16561546152 box36647_14_gram480_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x85a681a686546052506185a6865460525061405185a686546052506185a686546052506185a66052 box36647_14_gram480_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x85a681a686546052506185a6865460525061405185a68654 box36647_14_gram480_run16_eq (box36647_14_gram480_run24_eq)))

private def box36647_14_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram480_run24 0 0 4 5 (34233587601416) false).map Grid.toRows)
private def box36647_14_gram480_left : Option (Grid 11) := box36647_14_gram480_leftRows.map Grid.ofRows
private theorem box36647_14_gram480_left_eq : splitChild? row36647Orientation.signs box36647_14_gram480_run24 0 0 4 5 (34233587601416) false = box36647_14_gram480_left := by decide +kernel

private def box36647_14_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram480_run24 0 0 4 5 (34233587601416) true).map Grid.toRows)
private def box36647_14_gram480_right : Option (Grid 11) := box36647_14_gram480_rightRows.map Grid.ofRows
private theorem box36647_14_gram480_right_eq : splitChild? row36647Orientation.signs box36647_14_gram480_run24 0 0 4 5 (34233587601416) true = box36647_14_gram480_right := by decide +kernel

private def box36647_14_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram480_left.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154a4526052a9615061405180415021821085a681a674954265a16521659564865491548154615460525061425140518041))).map Grid.toRows)
private def box36647_14_gram481_run0 : Option (Grid 11) := box36647_14_gram481_run0Rows.map Grid.ofRows
private theorem box36647_14_gram481_run0_eq : (box36647_14_gram480_left.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154a4526052a9615061405180415021821085a681a674954265a16521659564865491548154615460525061425140518041)) = box36647_14_gram481_run0 := by decide +kernel

private def box36647_14_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram481_run0.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154a4526052a9615061405180415021821085a681a674954265a165216595648654))).map Grid.toRows)
private def box36647_14_gram481_run8 : Option (Grid 11) := box36647_14_gram481_run8Rows.map Grid.ofRows
private theorem box36647_14_gram481_run8_eq : (box36647_14_gram481_run0.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154a4526052a9615061405180415021821085a681a674954265a165216595648654)) = box36647_14_gram481_run8 := by decide +kernel

private def box36647_14_gram481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram481_run8.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154a4526052a96150614051804150218210))).map Grid.toRows)
private def box36647_14_gram481_run16 : Option (Grid 11) := box36647_14_gram481_run16Rows.map Grid.ofRows
private theorem box36647_14_gram481_run16_eq : (box36647_14_gram481_run8.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154a4526052a96150614051804150218210)) = box36647_14_gram481_run16 := by decide +kernel

private def box36647_14_gram481_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram481_run16.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154))).map Grid.toRows)
private def box36647_14_gram481_run24 : Option (Grid 11) := box36647_14_gram481_run24Rows.map Grid.ofRows
private theorem box36647_14_gram481_run24_eq : (box36647_14_gram481_run16.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154)) = box36647_14_gram481_run24 := by decide +kernel

private def box36647_14_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram481_run24.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a6))).map Grid.toRows)
private def box36647_14_gram481_run32 : Option (Grid 11) := box36647_14_gram481_run32Rows.map Grid.ofRows
private theorem box36647_14_gram481_run32_eq : (box36647_14_gram481_run24.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a6)) = box36647_14_gram481_run32 := by decide +kernel

private def box36647_14_gram481_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram481_run32.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961))).map Grid.toRows)
private def box36647_14_gram481_run40 : Option (Grid 11) := box36647_14_gram481_run40Rows.map Grid.ofRows
private theorem box36647_14_gram481_run40_eq : (box36647_14_gram481_run32.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961)) = box36647_14_gram481_run40 := by decide +kernel

private def box36647_14_gram481_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram481_run40.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a8))).map Grid.toRows)
private def box36647_14_gram481_run48 : Option (Grid 11) := box36647_14_gram481_run48Rows.map Grid.ofRows
private theorem box36647_14_gram481_run48_eq : (box36647_14_gram481_run40.bind (run row36647Orientation.signs 8 0x80737092874290418041829092708140812082a990a8)) = box36647_14_gram481_run48 := by decide +kernel

private def box36647_14_gram481_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram481_run48.bind (run row36647Orientation.signs 3 0x807370928742))).map Grid.toRows)
private def box36647_14_gram481_run56 : Option (Grid 11) := box36647_14_gram481_run56Rows.map Grid.ofRows
private theorem box36647_14_gram481_run56_eq : (box36647_14_gram481_run48.bind (run row36647Orientation.signs 3 0x807370928742)) = box36647_14_gram481_run56 := by decide +kernel

private theorem box36647_14_gram481_run : box36647_14_gram480_left.bind (run row36647Orientation.signs 59 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154a4526052a9615061405180415021821085a681a674954265a16521659564865491548154615460525061425140518041) = box36647_14_gram481_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154a4526052a9615061405180415021821085a681a674954265a16521659564865491548154615460525061425140518041 box36647_14_gram481_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154a4526052a9615061405180415021821085a681a674954265a165216595648654 box36647_14_gram481_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154a4526052a96150614051804150218210 box36647_14_gram481_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154 box36647_14_gram481_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a6 box36647_14_gram481_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961 box36647_14_gram481_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x80737092874290418041829092708140812082a990a8 box36647_14_gram481_run48_eq (box36647_14_gram481_run56_eq)))))))

def box36647_14_gram481 : Tree 11 := .close 59 0x80737092874290418041829092708140812082a990a840a89854725470837492874290a1a961a0617061405190418041821082a985a698548654765492547254915481547154a4526052a9615061405180415021821085a681a674954265a16521659564865491548154615460525061425140518041
private theorem box36647_14_gram481_checked : box36647_14_gram481.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram480_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram481_run (by decide +kernel)

private def box36647_14_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram480_right.bind (run row36647Orientation.signs 8 0x80418140812082a940a8a961a061804182109854925491548154a45240518041502185a681a64265a16586a4956461542154a4524251))).map Grid.toRows)
private def box36647_14_gram482_run0 : Option (Grid 11) := box36647_14_gram482_run0Rows.map Grid.ofRows
private theorem box36647_14_gram482_run0_eq : (box36647_14_gram480_right.bind (run row36647Orientation.signs 8 0x80418140812082a940a8a961a061804182109854925491548154a45240518041502185a681a64265a16586a4956461542154a4524251)) = box36647_14_gram482_run0 := by decide +kernel

private def box36647_14_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram482_run0.bind (run row36647Orientation.signs 8 0x80418140812082a940a8a961a061804182109854925491548154a45240518041502185a681a6))).map Grid.toRows)
private def box36647_14_gram482_run8 : Option (Grid 11) := box36647_14_gram482_run8Rows.map Grid.ofRows
private theorem box36647_14_gram482_run8_eq : (box36647_14_gram482_run0.bind (run row36647Orientation.signs 8 0x80418140812082a940a8a961a061804182109854925491548154a45240518041502185a681a6)) = box36647_14_gram482_run8 := by decide +kernel

private def box36647_14_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram482_run8.bind (run row36647Orientation.signs 8 0x80418140812082a940a8a961a0618041821098549254))).map Grid.toRows)
private def box36647_14_gram482_run16 : Option (Grid 11) := box36647_14_gram482_run16Rows.map Grid.ofRows
private theorem box36647_14_gram482_run16_eq : (box36647_14_gram482_run8.bind (run row36647Orientation.signs 8 0x80418140812082a940a8a961a0618041821098549254)) = box36647_14_gram482_run16 := by decide +kernel

private def box36647_14_gram482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram482_run16.bind (run row36647Orientation.signs 3 0x804181408120))).map Grid.toRows)
private def box36647_14_gram482_run24 : Option (Grid 11) := box36647_14_gram482_run24Rows.map Grid.ofRows
private theorem box36647_14_gram482_run24_eq : (box36647_14_gram482_run16.bind (run row36647Orientation.signs 3 0x804181408120)) = box36647_14_gram482_run24 := by decide +kernel

private theorem box36647_14_gram482_run : box36647_14_gram480_right.bind (run row36647Orientation.signs 27 0x80418140812082a940a8a961a061804182109854925491548154a45240518041502185a681a64265a16586a4956461542154a4524251) = box36647_14_gram482_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x80418140812082a940a8a961a061804182109854925491548154a45240518041502185a681a64265a16586a4956461542154a4524251 box36647_14_gram482_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x80418140812082a940a8a961a061804182109854925491548154a45240518041502185a681a6 box36647_14_gram482_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x80418140812082a940a8a961a0618041821098549254 box36647_14_gram482_run16_eq (box36647_14_gram482_run24_eq)))

def box36647_14_gram482 : Tree 11 := .close 27 0x80418140812082a940a8a961a061804182109854925491548154a45240518041502185a681a64265a16586a4956461542154a4524251
private theorem box36647_14_gram482_checked : box36647_14_gram482.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram480_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram482_run (by decide +kernel)

def box36647_14_gram480 : Tree 11 := .split 28 0x85a681a686546052506185a6865460525061405185a686546052506185a686546052506185a66052506186a4a465a2654265a16561546152 4 5 (34233587601416) box36647_14_gram481 box36647_14_gram482
private theorem box36647_14_gram480_checked : box36647_14_gram480.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram479_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram480_run box36647_14_gram480_left_eq box36647_14_gram480_right_eq box36647_14_gram481_checked box36647_14_gram482_checked

private def box36647_14_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram479_right.bind (run row36647Orientation.signs 8 0x8041405185a981a99854506185a985a66052a961506191546152a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_14_gram483_run0 : Option (Grid 11) := box36647_14_gram483_run0Rows.map Grid.ofRows
private theorem box36647_14_gram483_run0_eq : (box36647_14_gram479_right.bind (run row36647Orientation.signs 8 0x8041405185a981a99854506185a985a66052a961506191546152a2654265a1652165956461546152)) = box36647_14_gram483_run0 := by decide +kernel

private def box36647_14_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram483_run0.bind (run row36647Orientation.signs 8 0x8041405185a981a99854506185a985a66052a96150619154))).map Grid.toRows)
private def box36647_14_gram483_run8 : Option (Grid 11) := box36647_14_gram483_run8Rows.map Grid.ofRows
private theorem box36647_14_gram483_run8_eq : (box36647_14_gram483_run0.bind (run row36647Orientation.signs 8 0x8041405185a981a99854506185a985a66052a96150619154)) = box36647_14_gram483_run8 := by decide +kernel

private def box36647_14_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram483_run8.bind (run row36647Orientation.signs 4 0x8041405185a981a9))).map Grid.toRows)
private def box36647_14_gram483_run16 : Option (Grid 11) := box36647_14_gram483_run16Rows.map Grid.ofRows
private theorem box36647_14_gram483_run16_eq : (box36647_14_gram483_run8.bind (run row36647Orientation.signs 4 0x8041405185a981a9)) = box36647_14_gram483_run16 := by decide +kernel

private theorem box36647_14_gram483_run : box36647_14_gram479_right.bind (run row36647Orientation.signs 20 0x8041405185a981a99854506185a985a66052a961506191546152a2654265a1652165956461546152) = box36647_14_gram483_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x8041405185a981a99854506185a985a66052a961506191546152a2654265a1652165956461546152 box36647_14_gram483_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x8041405185a981a99854506185a985a66052a96150619154 box36647_14_gram483_run8_eq (box36647_14_gram483_run16_eq))

private def box36647_14_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram483_run16 0 0 4 5 (34233587601416) false).map Grid.toRows)
private def box36647_14_gram483_left : Option (Grid 11) := box36647_14_gram483_leftRows.map Grid.ofRows
private theorem box36647_14_gram483_left_eq : splitChild? row36647Orientation.signs box36647_14_gram483_run16 0 0 4 5 (34233587601416) false = box36647_14_gram483_left := by decide +kernel

private def box36647_14_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram483_run16 0 0 4 5 (34233587601416) true).map Grid.toRows)
private def box36647_14_gram483_right : Option (Grid 11) := box36647_14_gram483_rightRows.map Grid.ofRows
private theorem box36647_14_gram483_right_eq : splitChild? row36647Orientation.signs box36647_14_gram483_run16 0 0 4 5 (34233587601416) true = box36647_14_gram483_right := by decide +kernel

private def box36647_14_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram483_left.bind (run row36647Orientation.signs 8 0x8140812082a940a840959854a961a061506180418120821085a982a990a892769854765492549154a4526152a961a06190418041821085a981a974954265a16521659564985491548154615442514051))).map Grid.toRows)
private def box36647_14_gram484_run0 : Option (Grid 11) := box36647_14_gram484_run0Rows.map Grid.ofRows
private theorem box36647_14_gram484_run0_eq : (box36647_14_gram483_left.bind (run row36647Orientation.signs 8 0x8140812082a940a840959854a961a061506180418120821085a982a990a892769854765492549154a4526152a961a06190418041821085a981a974954265a16521659564985491548154615442514051)) = box36647_14_gram484_run0 := by decide +kernel

private def box36647_14_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram484_run0.bind (run row36647Orientation.signs 8 0x8140812082a940a840959854a961a061506180418120821085a982a990a892769854765492549154a4526152a961a06190418041821085a981a974954265a165))).map Grid.toRows)
private def box36647_14_gram484_run8 : Option (Grid 11) := box36647_14_gram484_run8Rows.map Grid.ofRows
private theorem box36647_14_gram484_run8_eq : (box36647_14_gram484_run0.bind (run row36647Orientation.signs 8 0x8140812082a940a840959854a961a061506180418120821085a982a990a892769854765492549154a4526152a961a06190418041821085a981a974954265a165)) = box36647_14_gram484_run8 := by decide +kernel

private def box36647_14_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram484_run8.bind (run row36647Orientation.signs 8 0x8140812082a940a840959854a961a061506180418120821085a982a990a892769854765492549154a4526152a961a061))).map Grid.toRows)
private def box36647_14_gram484_run16 : Option (Grid 11) := box36647_14_gram484_run16Rows.map Grid.ofRows
private theorem box36647_14_gram484_run16_eq : (box36647_14_gram484_run8.bind (run row36647Orientation.signs 8 0x8140812082a940a840959854a961a061506180418120821085a982a990a892769854765492549154a4526152a961a061)) = box36647_14_gram484_run16 := by decide +kernel

private def box36647_14_gram484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram484_run16.bind (run row36647Orientation.signs 8 0x8140812082a940a840959854a961a061506180418120821085a982a990a89276))).map Grid.toRows)
private def box36647_14_gram484_run24 : Option (Grid 11) := box36647_14_gram484_run24Rows.map Grid.ofRows
private theorem box36647_14_gram484_run24_eq : (box36647_14_gram484_run16.bind (run row36647Orientation.signs 8 0x8140812082a940a840959854a961a061506180418120821085a982a990a89276)) = box36647_14_gram484_run24 := by decide +kernel

private def box36647_14_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram484_run24.bind (run row36647Orientation.signs 8 0x8140812082a940a840959854a961a061))).map Grid.toRows)
private def box36647_14_gram484_run32 : Option (Grid 11) := box36647_14_gram484_run32Rows.map Grid.ofRows
private theorem box36647_14_gram484_run32_eq : (box36647_14_gram484_run24.bind (run row36647Orientation.signs 8 0x8140812082a940a840959854a961a061)) = box36647_14_gram484_run32 := by decide +kernel

private theorem box36647_14_gram484_run : box36647_14_gram483_left.bind (run row36647Orientation.signs 40 0x8140812082a940a840959854a961a061506180418120821085a982a990a892769854765492549154a4526152a961a06190418041821085a981a974954265a16521659564985491548154615442514051) = box36647_14_gram484_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x8140812082a940a840959854a961a061506180418120821085a982a990a892769854765492549154a4526152a961a06190418041821085a981a974954265a16521659564985491548154615442514051 box36647_14_gram484_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x8140812082a940a840959854a961a061506180418120821085a982a990a892769854765492549154a4526152a961a06190418041821085a981a974954265a165 box36647_14_gram484_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x8140812082a940a840959854a961a061506180418120821085a982a990a892769854765492549154a4526152a961a061 box36647_14_gram484_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x8140812082a940a840959854a961a061506180418120821085a982a990a89276 box36647_14_gram484_run24_eq (box36647_14_gram484_run32_eq))))

def box36647_14_gram484 : Tree 11 := .close 40 0x8140812082a940a840959854a961a061506180418120821085a982a990a892769854765492549154a4526152a961a06190418041821085a981a974954265a16521659564985491548154615442514051
private theorem box36647_14_gram484_checked : box36647_14_gram484.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram483_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram484_run (by decide +kernel)

private def box36647_14_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram483_right.bind (run row36647Orientation.signs 8 0x914090a840a89854a961a06140518041502185a9a465a165956491548154615421549054a4524251))).map Grid.toRows)
private def box36647_14_gram485_run0 : Option (Grid 11) := box36647_14_gram485_run0Rows.map Grid.ofRows
private theorem box36647_14_gram485_run0_eq : (box36647_14_gram483_right.bind (run row36647Orientation.signs 8 0x914090a840a89854a961a06140518041502185a9a465a165956491548154615421549054a4524251)) = box36647_14_gram485_run0 := by decide +kernel

private def box36647_14_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram485_run0.bind (run row36647Orientation.signs 8 0x914090a840a89854a961a06140518041502185a9a465a165))).map Grid.toRows)
private def box36647_14_gram485_run8 : Option (Grid 11) := box36647_14_gram485_run8Rows.map Grid.ofRows
private theorem box36647_14_gram485_run8_eq : (box36647_14_gram485_run0.bind (run row36647Orientation.signs 8 0x914090a840a89854a961a06140518041502185a9a465a165)) = box36647_14_gram485_run8 := by decide +kernel

private def box36647_14_gram485_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram485_run8.bind (run row36647Orientation.signs 4 0x914090a840a89854))).map Grid.toRows)
private def box36647_14_gram485_run16 : Option (Grid 11) := box36647_14_gram485_run16Rows.map Grid.ofRows
private theorem box36647_14_gram485_run16_eq : (box36647_14_gram485_run8.bind (run row36647Orientation.signs 4 0x914090a840a89854)) = box36647_14_gram485_run16 := by decide +kernel

private theorem box36647_14_gram485_run : box36647_14_gram483_right.bind (run row36647Orientation.signs 20 0x914090a840a89854a961a06140518041502185a9a465a165956491548154615421549054a4524251) = box36647_14_gram485_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x914090a840a89854a961a06140518041502185a9a465a165956491548154615421549054a4524251 box36647_14_gram485_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x914090a840a89854a961a06140518041502185a9a465a165 box36647_14_gram485_run8_eq (box36647_14_gram485_run16_eq))

def box36647_14_gram485 : Tree 11 := .close 20 0x914090a840a89854a961a06140518041502185a9a465a165956491548154615421549054a4524251
private theorem box36647_14_gram485_checked : box36647_14_gram485.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram483_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram485_run (by decide +kernel)

def box36647_14_gram483 : Tree 11 := .split 20 0x8041405185a981a99854506185a985a66052a961506191546152a2654265a1652165956461546152 4 5 (34233587601416) box36647_14_gram484 box36647_14_gram485
private theorem box36647_14_gram483_checked : box36647_14_gram483.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram479_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram483_run box36647_14_gram483_left_eq box36647_14_gram483_right_eq box36647_14_gram484_checked box36647_14_gram485_checked

def box36647_14_gram479 : Tree 11 := .split 12 0x9041a052405150212165615421a661949154a96498649564 5 6 (139024183135517) box36647_14_gram480 box36647_14_gram483
private theorem box36647_14_gram479_checked : box36647_14_gram479.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram469_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram479_run box36647_14_gram479_left_eq box36647_14_gram479_right_eq box36647_14_gram480_checked box36647_14_gram483_checked

def box36647_14_gram469 : Tree 11 := .split 0 0x0 4 6 (-188337404563329) box36647_14_gram470 box36647_14_gram479
theorem box36647_14_gram469_checked : box36647_14_gram469.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram468_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram469_run box36647_14_gram469_left_eq box36647_14_gram469_right_eq box36647_14_gram470_checked box36647_14_gram479_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

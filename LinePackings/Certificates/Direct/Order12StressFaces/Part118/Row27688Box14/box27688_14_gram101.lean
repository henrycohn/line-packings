module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

/-! # Gram checks for row 27688 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram87_right.bind (run row27688Orientation.signs 8 0x43a7b375a47175a3a173a387a0877031))).map Grid.toRows)
private def box27688_14_gram101_run0 : Option (Grid 12) := box27688_14_gram101_run0Rows.map Grid.ofRows
private theorem box27688_14_gram101_run0_eq : (box27688_14_gram87_right.bind (run row27688Orientation.signs 8 0x43a7b375a47175a3a173a387a0877031)) = box27688_14_gram101_run0 := by decide +kernel

private theorem box27688_14_gram101_run : box27688_14_gram87_right.bind (run row27688Orientation.signs 8 0x43a7b375a47175a3a173a387a0877031) = box27688_14_gram101_run0 :=
  box27688_14_gram101_run0_eq

private def box27688_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram101_run0 0 0 1 7 (-61216553046243) false).map Grid.toRows)
private def box27688_14_gram101_left : Option (Grid 12) := box27688_14_gram101_leftRows.map Grid.ofRows
private theorem box27688_14_gram101_left_eq : splitChild? row27688Orientation.signs box27688_14_gram101_run0 0 0 1 7 (-61216553046243) false = box27688_14_gram101_left := by decide +kernel

private def box27688_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram101_run0 0 0 1 7 (-61216553046243) true).map Grid.toRows)
private def box27688_14_gram101_right : Option (Grid 12) := box27688_14_gram101_rightRows.map Grid.ofRows
private theorem box27688_14_gram101_right_eq : splitChild? row27688Orientation.signs box27688_14_gram101_run0 0 0 1 7 (-61216553046243) true = box27688_14_gram101_right := by decide +kernel

private def box27688_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram101_left.bind (run row27688Orientation.signs 9 0xa940a073a4714031a1878173637143717031))).map Grid.toRows)
private def box27688_14_gram102_run0 : Option (Grid 12) := box27688_14_gram102_run0Rows.map Grid.ofRows
private theorem box27688_14_gram102_run0_eq : (box27688_14_gram101_left.bind (run row27688Orientation.signs 9 0xa940a073a4714031a1878173637143717031)) = box27688_14_gram102_run0 := by decide +kernel

private theorem box27688_14_gram102_run : box27688_14_gram101_left.bind (run row27688Orientation.signs 9 0xa940a073a4714031a1878173637143717031) = box27688_14_gram102_run0 :=
  box27688_14_gram102_run0_eq

private def box27688_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram102_run0 0 0 3 7 (56950515234957) false).map Grid.toRows)
private def box27688_14_gram102_left : Option (Grid 12) := box27688_14_gram102_leftRows.map Grid.ofRows
private theorem box27688_14_gram102_left_eq : splitChild? row27688Orientation.signs box27688_14_gram102_run0 0 0 3 7 (56950515234957) false = box27688_14_gram102_left := by decide +kernel

private def box27688_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram102_run0 0 0 3 7 (56950515234957) true).map Grid.toRows)
private def box27688_14_gram102_right : Option (Grid 12) := box27688_14_gram102_rightRows.map Grid.ofRows
private theorem box27688_14_gram102_right_eq : splitChild? row27688Orientation.signs box27688_14_gram102_run0 0 0 3 7 (56950515234957) true = box27688_14_gram102_right := by decide +kernel

private def box27688_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram102_left.bind (run row27688Orientation.signs 32 0xb761762161b721b721b6b17661a5b265b573b273b173b562a652a632763263b9b3a952b621a5b375b175b26596a3b573b2735273a653b562635275325371a940b3a952b6b3a5a675b26575a390a3b573b2735273a4715371a940b3a952b6b3a575a390a3b573b273a273a1732173a0736372a471537140313270a940b3a9a387a187b37575a3b5738173a073537143717031))).map Grid.toRows)
private def box27688_14_gram103_run0 : Option (Grid 12) := box27688_14_gram103_run0Rows.map Grid.ofRows
private theorem box27688_14_gram103_run0_eq : (box27688_14_gram102_left.bind (run row27688Orientation.signs 32 0xb761762161b721b721b6b17661a5b265b573b273b173b562a652a632763263b9b3a952b621a5b375b175b26596a3b573b2735273a653b562635275325371a940b3a952b6b3a5a675b26575a390a3b573b2735273a4715371a940b3a952b6b3a575a390a3b573b273a273a1732173a0736372a471537140313270a940b3a9a387a187b37575a3b5738173a073537143717031)) = box27688_14_gram103_run0 := by decide +kernel

private def box27688_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram103_run0.bind (run row27688Orientation.signs 32 0xb761762161b721b721b6b17661a5b265b573b273b173b562a652a632763263b9b3a952b621a5b375b175b26596a3b573b2735273a653b562635275325371a940b3a952b6b3a5a675b26575a390a3b573b273))).map Grid.toRows)
private def box27688_14_gram103_run32 : Option (Grid 12) := box27688_14_gram103_run32Rows.map Grid.ofRows
private theorem box27688_14_gram103_run32_eq : (box27688_14_gram103_run0.bind (run row27688Orientation.signs 32 0xb761762161b721b721b6b17661a5b265b573b273b173b562a652a632763263b9b3a952b621a5b375b175b26596a3b573b2735273a653b562635275325371a940b3a952b6b3a5a675b26575a390a3b573b273)) = box27688_14_gram103_run32 := by decide +kernel

private def box27688_14_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram103_run32.bind (run row27688Orientation.signs 9 0xb761762161b721b721b6b17661a5b265b573))).map Grid.toRows)
private def box27688_14_gram103_run64 : Option (Grid 12) := box27688_14_gram103_run64Rows.map Grid.ofRows
private theorem box27688_14_gram103_run64_eq : (box27688_14_gram103_run32.bind (run row27688Orientation.signs 9 0xb761762161b721b721b6b17661a5b265b573)) = box27688_14_gram103_run64 := by decide +kernel

private theorem box27688_14_gram103_run : box27688_14_gram102_left.bind (run row27688Orientation.signs 73 0xb761762161b721b721b6b17661a5b265b573b273b173b562a652a632763263b9b3a952b621a5b375b175b26596a3b573b2735273a653b562635275325371a940b3a952b6b3a5a675b26575a390a3b573b2735273a4715371a940b3a952b6b3a575a390a3b573b273a273a1732173a0736372a471537140313270a940b3a9a387a187b37575a3b5738173a073537143717031) = box27688_14_gram103_run64 :=
  run_from_eq row27688Orientation.signs 32 41 0xb761762161b721b721b6b17661a5b265b573b273b173b562a652a632763263b9b3a952b621a5b375b175b26596a3b573b2735273a653b562635275325371a940b3a952b6b3a5a675b26575a390a3b573b2735273a4715371a940b3a952b6b3a575a390a3b573b273a273a1732173a0736372a471537140313270a940b3a9a387a187b37575a3b5738173a073537143717031 box27688_14_gram103_run0_eq (run_from_eq row27688Orientation.signs 32 9 0xb761762161b721b721b6b17661a5b265b573b273b173b562a652a632763263b9b3a952b621a5b375b175b26596a3b573b2735273a653b562635275325371a940b3a952b6b3a5a675b26575a390a3b573b273 box27688_14_gram103_run32_eq (box27688_14_gram103_run64_eq))

def box27688_14_gram103 : Tree 12 := .close 73 0xb761762161b721b721b6b17661a5b265b573b273b173b562a652a632763263b9b3a952b621a5b375b175b26596a3b573b2735273a653b562635275325371a940b3a952b6b3a5a675b26575a390a3b573b2735273a4715371a940b3a952b6b3a575a390a3b573b273a273a1732173a0736372a471537140313270a940b3a9a387a187b37575a3b5738173a073537143717031
private theorem box27688_14_gram103_checked : box27688_14_gram103.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram103_run (by decide +kernel)

private def box27688_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram102_right.bind (run row27688Orientation.signs 20 0xa15252b6b5a352a3b273a273a1732173b571b37153713270b3a7b1a7a387a187b175b17381737031))).map Grid.toRows)
private def box27688_14_gram104_run0 : Option (Grid 12) := box27688_14_gram104_run0Rows.map Grid.ofRows
private theorem box27688_14_gram104_run0_eq : (box27688_14_gram102_right.bind (run row27688Orientation.signs 20 0xa15252b6b5a352a3b273a273a1732173b571b37153713270b3a7b1a7a387a187b175b17381737031)) = box27688_14_gram104_run0 := by decide +kernel

private theorem box27688_14_gram104_run : box27688_14_gram102_right.bind (run row27688Orientation.signs 20 0xa15252b6b5a352a3b273a273a1732173b571b37153713270b3a7b1a7a387a187b175b17381737031) = box27688_14_gram104_run0 :=
  box27688_14_gram104_run0_eq

def box27688_14_gram104 : Tree 12 := .close 20 0xa15252b6b5a352a3b273a273a1732173b571b37153713270b3a7b1a7a387a187b175b17381737031
private theorem box27688_14_gram104_checked : box27688_14_gram104.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram104_run (by decide +kernel)

def box27688_14_gram102 : Tree 12 := .split 9 0xa940a073a4714031a1878173637143717031 3 7 (56950515234957) box27688_14_gram103 box27688_14_gram104
private theorem box27688_14_gram102_checked : box27688_14_gram102.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram102_run box27688_14_gram102_left_eq box27688_14_gram102_right_eq box27688_14_gram103_checked box27688_14_gram104_checked

private def box27688_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram101_right.bind (run row27688Orientation.signs 7 0xa940a4714031a187a07343717031))).map Grid.toRows)
private def box27688_14_gram105_run0 : Option (Grid 12) := box27688_14_gram105_run0Rows.map Grid.ofRows
private theorem box27688_14_gram105_run0_eq : (box27688_14_gram101_right.bind (run row27688Orientation.signs 7 0xa940a4714031a187a07343717031)) = box27688_14_gram105_run0 := by decide +kernel

private theorem box27688_14_gram105_run : box27688_14_gram101_right.bind (run row27688Orientation.signs 7 0xa940a4714031a187a07343717031) = box27688_14_gram105_run0 :=
  box27688_14_gram105_run0_eq

private def box27688_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram105_run0 0 0 3 7 (56950515234957) false).map Grid.toRows)
private def box27688_14_gram105_left : Option (Grid 12) := box27688_14_gram105_leftRows.map Grid.ofRows
private theorem box27688_14_gram105_left_eq : splitChild? row27688Orientation.signs box27688_14_gram105_run0 0 0 3 7 (56950515234957) false = box27688_14_gram105_left := by decide +kernel

private def box27688_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram105_run0 0 0 3 7 (56950515234957) true).map Grid.toRows)
private def box27688_14_gram105_right : Option (Grid 12) := box27688_14_gram105_rightRows.map Grid.ofRows
private theorem box27688_14_gram105_right_eq : splitChild? row27688Orientation.signs box27688_14_gram105_run0 0 0 3 7 (56950515234957) true = box27688_14_gram105_right := by decide +kernel

private def box27688_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram105_left.bind (run row27688Orientation.signs 19 0x7532537132a052b675a3b573b273a2735273a07353713270b3a9a387b37575a3b57353717031))).map Grid.toRows)
private def box27688_14_gram106_run0 : Option (Grid 12) := box27688_14_gram106_run0Rows.map Grid.ofRows
private theorem box27688_14_gram106_run0_eq : (box27688_14_gram105_left.bind (run row27688Orientation.signs 19 0x7532537132a052b675a3b573b273a2735273a07353713270b3a9a387b37575a3b57353717031)) = box27688_14_gram106_run0 := by decide +kernel

private theorem box27688_14_gram106_run : box27688_14_gram105_left.bind (run row27688Orientation.signs 19 0x7532537132a052b675a3b573b273a2735273a07353713270b3a9a387b37575a3b57353717031) = box27688_14_gram106_run0 :=
  box27688_14_gram106_run0_eq

def box27688_14_gram106 : Tree 12 := .close 19 0x7532537132a052b675a3b573b273a2735273a07353713270b3a9a387b37575a3b57353717031
private theorem box27688_14_gram106_checked : box27688_14_gram106.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram105_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram106_run (by decide +kernel)

private def box27688_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram105_right.bind (run row27688Orientation.signs 11 0x52b6b5a352a3b573b273a2733270b3a7a38753717031))).map Grid.toRows)
private def box27688_14_gram107_run0 : Option (Grid 12) := box27688_14_gram107_run0Rows.map Grid.ofRows
private theorem box27688_14_gram107_run0_eq : (box27688_14_gram105_right.bind (run row27688Orientation.signs 11 0x52b6b5a352a3b573b273a2733270b3a7a38753717031)) = box27688_14_gram107_run0 := by decide +kernel

private theorem box27688_14_gram107_run : box27688_14_gram105_right.bind (run row27688Orientation.signs 11 0x52b6b5a352a3b573b273a2733270b3a7a38753717031) = box27688_14_gram107_run0 :=
  box27688_14_gram107_run0_eq

def box27688_14_gram107 : Tree 12 := .close 11 0x52b6b5a352a3b573b273a2733270b3a7a38753717031
private theorem box27688_14_gram107_checked : box27688_14_gram107.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram105_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram107_run (by decide +kernel)

def box27688_14_gram105 : Tree 12 := .split 7 0xa940a4714031a187a07343717031 3 7 (56950515234957) box27688_14_gram106 box27688_14_gram107
private theorem box27688_14_gram105_checked : box27688_14_gram105.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram101_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram105_run box27688_14_gram105_left_eq box27688_14_gram105_right_eq box27688_14_gram106_checked box27688_14_gram107_checked

def box27688_14_gram101 : Tree 12 := .split 8 0x43a7b375a47175a3a173a387a0877031 1 7 (-61216553046243) box27688_14_gram102 box27688_14_gram105
theorem box27688_14_gram101_checked : box27688_14_gram101.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram87_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram101_run box27688_14_gram101_left_eq box27688_14_gram101_right_eq box27688_14_gram102_checked box27688_14_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

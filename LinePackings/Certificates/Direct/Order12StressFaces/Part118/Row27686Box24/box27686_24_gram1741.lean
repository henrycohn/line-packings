module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1729_right.bind (run row27686Orientation.signs 23 0x61a5a62161a5a6212130321061a5a2732173a6212130321061a52173a62121303210a27321732130321043a7a371))).map Grid.toRows)
private def box27686_24_gram1741_run0 : Option (Grid 12) := box27686_24_gram1741_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1741_run0_eq : (box27686_24_gram1729_right.bind (run row27686Orientation.signs 23 0x61a5a62161a5a6212130321061a5a2732173a6212130321061a52173a62121303210a27321732130321043a7a371)) = box27686_24_gram1741_run0 := by decide +kernel

private theorem box27686_24_gram1741_run : box27686_24_gram1729_right.bind (run row27686Orientation.signs 23 0x61a5a62161a5a6212130321061a5a2732173a6212130321061a52173a62121303210a27321732130321043a7a371) = box27686_24_gram1741_run0 :=
  box27686_24_gram1741_run0_eq

private def box27686_24_gram1741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1741_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1741_left : Option (Grid 12) := box27686_24_gram1741_leftRows.map Grid.ofRows
private theorem box27686_24_gram1741_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1741_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1741_left := by decide +kernel

private def box27686_24_gram1741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1741_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1741_right : Option (Grid 12) := box27686_24_gram1741_rightRows.map Grid.ofRows
private theorem box27686_24_gram1741_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1741_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1741_right := by decide +kernel

private def box27686_24_gram1742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1741_left.bind (run row27686Orientation.signs 2 0x43717621))).map Grid.toRows)
private def box27686_24_gram1742_run0 : Option (Grid 12) := box27686_24_gram1742_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1742_run0_eq : (box27686_24_gram1741_left.bind (run row27686Orientation.signs 2 0x43717621)) = box27686_24_gram1742_run0 := by decide +kernel

private theorem box27686_24_gram1742_run : box27686_24_gram1741_left.bind (run row27686Orientation.signs 2 0x43717621) = box27686_24_gram1742_run0 :=
  box27686_24_gram1742_run0_eq

private def box27686_24_gram1742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1742_run0 0 0 1 10 (128537770835581) false).map Grid.toRows)
private def box27686_24_gram1742_left : Option (Grid 12) := box27686_24_gram1742_leftRows.map Grid.ofRows
private theorem box27686_24_gram1742_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1742_run0 0 0 1 10 (128537770835581) false = box27686_24_gram1742_left := by decide +kernel

private def box27686_24_gram1742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1742_run0 0 0 1 10 (128537770835581) true).map Grid.toRows)
private def box27686_24_gram1742_right : Option (Grid 12) := box27686_24_gram1742_rightRows.map Grid.ofRows
private theorem box27686_24_gram1742_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1742_run0 0 0 1 10 (128537770835581) true = box27686_24_gram1742_right := by decide +kernel

private def box27686_24_gram1743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1742_left.bind (run row27686Orientation.signs 13 0x87a1817387a191408173403143a7617587a375a182a1a471a371))).map Grid.toRows)
private def box27686_24_gram1743_run0 : Option (Grid 12) := box27686_24_gram1743_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1743_run0_eq : (box27686_24_gram1742_left.bind (run row27686Orientation.signs 13 0x87a1817387a191408173403143a7617587a375a182a1a471a371)) = box27686_24_gram1743_run0 := by decide +kernel

private theorem box27686_24_gram1743_run : box27686_24_gram1742_left.bind (run row27686Orientation.signs 13 0x87a1817387a191408173403143a7617587a375a182a1a471a371) = box27686_24_gram1743_run0 :=
  box27686_24_gram1743_run0_eq

private def box27686_24_gram1743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1743_run0 0 0 3 7 (36994971406360) false).map Grid.toRows)
private def box27686_24_gram1743_left : Option (Grid 12) := box27686_24_gram1743_leftRows.map Grid.ofRows
private theorem box27686_24_gram1743_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1743_run0 0 0 3 7 (36994971406360) false = box27686_24_gram1743_left := by decide +kernel

private def box27686_24_gram1743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1743_run0 0 0 3 7 (36994971406360) true).map Grid.toRows)
private def box27686_24_gram1743_right : Option (Grid 12) := box27686_24_gram1743_rightRows.map Grid.ofRows
private theorem box27686_24_gram1743_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1743_run0 0 0 3 7 (36994971406360) true = box27686_24_gram1743_right := by decide +kernel

private def box27686_24_gram1744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1743_left.bind (run row27686Orientation.signs 32 0x7183816282612130321086b996b898b661a582738173217396719731a6218621762198402130321084a787a382a3a27382738173217380739143a37143717031))).map Grid.toRows)
private def box27686_24_gram1744_run0 : Option (Grid 12) := box27686_24_gram1744_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1744_run0_eq : (box27686_24_gram1743_left.bind (run row27686Orientation.signs 32 0x7183816282612130321086b996b898b661a582738173217396719731a6218621762198402130321084a787a382a3a27382738173217380739143a37143717031)) = box27686_24_gram1744_run0 := by decide +kernel

private theorem box27686_24_gram1744_run : box27686_24_gram1743_left.bind (run row27686Orientation.signs 32 0x7183816282612130321086b996b898b661a582738173217396719731a6218621762198402130321084a787a382a3a27382738173217380739143a37143717031) = box27686_24_gram1744_run0 :=
  box27686_24_gram1744_run0_eq

def box27686_24_gram1744 : Tree 12 := .close 32 0x7183816282612130321086b996b898b661a582738173217396719731a6218621762198402130321084a787a382a3a27382738173217380739143a37143717031
private theorem box27686_24_gram1744_checked : box27686_24_gram1744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1743_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1744_run (by decide +kernel)

private def box27686_24_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1743_right.bind (run row27686Orientation.signs 30 0x816281328261321086b996b898b661a582738173217396719731a621862176219840321084a787a382a3a27382738173217380739143a37143717031))).map Grid.toRows)
private def box27686_24_gram1745_run0 : Option (Grid 12) := box27686_24_gram1745_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1745_run0_eq : (box27686_24_gram1743_right.bind (run row27686Orientation.signs 30 0x816281328261321086b996b898b661a582738173217396719731a621862176219840321084a787a382a3a27382738173217380739143a37143717031)) = box27686_24_gram1745_run0 := by decide +kernel

private theorem box27686_24_gram1745_run : box27686_24_gram1743_right.bind (run row27686Orientation.signs 30 0x816281328261321086b996b898b661a582738173217396719731a621862176219840321084a787a382a3a27382738173217380739143a37143717031) = box27686_24_gram1745_run0 :=
  box27686_24_gram1745_run0_eq

def box27686_24_gram1745 : Tree 12 := .close 30 0x816281328261321086b996b898b661a582738173217396719731a621862176219840321084a787a382a3a27382738173217380739143a37143717031
private theorem box27686_24_gram1745_checked : box27686_24_gram1745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1743_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1745_run (by decide +kernel)

def box27686_24_gram1743 : Tree 12 := .split 13 0x87a1817387a191408173403143a7617587a375a182a1a471a371 3 7 (36994971406360) box27686_24_gram1744 box27686_24_gram1745
private theorem box27686_24_gram1743_checked : box27686_24_gram1743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1742_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1743_run box27686_24_gram1743_left_eq box27686_24_gram1743_right_eq box27686_24_gram1744_checked box27686_24_gram1745_checked

private def box27686_24_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1742_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_24_gram1746_run0 : Option (Grid 12) := box27686_24_gram1746_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1746_run0_eq : (box27686_24_gram1742_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_24_gram1746_run0 := by decide +kernel

private theorem box27686_24_gram1746_run : box27686_24_gram1742_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_24_gram1746_run0 :=
  box27686_24_gram1746_run0_eq

private def box27686_24_gram1746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1746_run0 0 0 3 7 (36994971406360) false).map Grid.toRows)
private def box27686_24_gram1746_left : Option (Grid 12) := box27686_24_gram1746_leftRows.map Grid.ofRows
private theorem box27686_24_gram1746_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1746_run0 0 0 3 7 (36994971406360) false = box27686_24_gram1746_left := by decide +kernel

private def box27686_24_gram1746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1746_run0 0 0 3 7 (36994971406360) true).map Grid.toRows)
private def box27686_24_gram1746_right : Option (Grid 12) := box27686_24_gram1746_rightRows.map Grid.ofRows
private theorem box27686_24_gram1746_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1746_run0 0 0 3 7 (36994971406360) true = box27686_24_gram1746_right := by decide +kernel

private def box27686_24_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1746_left.bind (run row27686Orientation.signs 32 0x61a5a62186212130321061a58573a2738273817387a182a1a621914021303210957475a3a2732173914390435471537140312130321043a787a375a32173a37153714371))).map Grid.toRows)
private def box27686_24_gram1747_run0 : Option (Grid 12) := box27686_24_gram1747_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1747_run0_eq : (box27686_24_gram1746_left.bind (run row27686Orientation.signs 32 0x61a5a62186212130321061a58573a2738273817387a182a1a621914021303210957475a3a2732173914390435471537140312130321043a787a375a32173a37153714371)) = box27686_24_gram1747_run0 := by decide +kernel

private def box27686_24_gram1747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1747_run0.bind (run row27686Orientation.signs 2 0x61a5a621))).map Grid.toRows)
private def box27686_24_gram1747_run32 : Option (Grid 12) := box27686_24_gram1747_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1747_run32_eq : (box27686_24_gram1747_run0.bind (run row27686Orientation.signs 2 0x61a5a621)) = box27686_24_gram1747_run32 := by decide +kernel

private theorem box27686_24_gram1747_run : box27686_24_gram1746_left.bind (run row27686Orientation.signs 34 0x61a5a62186212130321061a58573a2738273817387a182a1a621914021303210957475a3a2732173914390435471537140312130321043a787a375a32173a37153714371) = box27686_24_gram1747_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61a5a62186212130321061a58573a2738273817387a182a1a621914021303210957475a3a2732173914390435471537140312130321043a787a375a32173a37153714371 box27686_24_gram1747_run0_eq (box27686_24_gram1747_run32_eq)

private def box27686_24_gram1747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1747_run32 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1747_left : Option (Grid 12) := box27686_24_gram1747_leftRows.map Grid.ofRows
private theorem box27686_24_gram1747_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1747_run32 0 0 1 7 (-43633568092963) false = box27686_24_gram1747_left := by decide +kernel

private def box27686_24_gram1747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1747_run32 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1747_right : Option (Grid 12) := box27686_24_gram1747_rightRows.map Grid.ofRows
private theorem box27686_24_gram1747_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1747_run32 0 0 1 7 (-43633568092963) true = box27686_24_gram1747_right := by decide +kernel

private def box27686_24_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1747_left.bind (run row27686Orientation.signs 31 0x96b898b6967186717621984086b984a798b6617587a375a380a32173a07380739853975395439143904396719571a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_24_gram1748_run0 : Option (Grid 12) := box27686_24_gram1748_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1748_run0_eq : (box27686_24_gram1747_left.bind (run row27686Orientation.signs 31 0x96b898b6967186717621984086b984a798b6617587a375a380a32173a07380739853975395439143904396719571a4715471a37153714371973170317621)) = box27686_24_gram1748_run0 := by decide +kernel

private theorem box27686_24_gram1748_run : box27686_24_gram1747_left.bind (run row27686Orientation.signs 31 0x96b898b6967186717621984086b984a798b6617587a375a380a32173a07380739853975395439143904396719571a4715471a37153714371973170317621) = box27686_24_gram1748_run0 :=
  box27686_24_gram1748_run0_eq

def box27686_24_gram1748 : Tree 12 := .close 31 0x96b898b6967186717621984086b984a798b6617587a375a380a32173a07380739853975395439143904396719571a4715471a37153714371973170317621
private theorem box27686_24_gram1748_checked : box27686_24_gram1748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1747_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1748_run (by decide +kernel)

private def box27686_24_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1747_right.bind (run row27686Orientation.signs 32 0x763263717631321063b996b8b39898b6617575a32173985395439671867154715371973176212130321086b998b6617587a375a385738173217398539543914387a175a1967195715471a3715371437197317621))).map Grid.toRows)
private def box27686_24_gram1749_run0 : Option (Grid 12) := box27686_24_gram1749_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1749_run0_eq : (box27686_24_gram1747_right.bind (run row27686Orientation.signs 32 0x763263717631321063b996b8b39898b6617575a32173985395439671867154715371973176212130321086b998b6617587a375a385738173217398539543914387a175a1967195715471a3715371437197317621)) = box27686_24_gram1749_run0 := by decide +kernel

private def box27686_24_gram1749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1749_run0.bind (run row27686Orientation.signs 10 0x763263717631321063b996b8b39898b6617575a3))).map Grid.toRows)
private def box27686_24_gram1749_run32 : Option (Grid 12) := box27686_24_gram1749_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1749_run32_eq : (box27686_24_gram1749_run0.bind (run row27686Orientation.signs 10 0x763263717631321063b996b8b39898b6617575a3)) = box27686_24_gram1749_run32 := by decide +kernel

private theorem box27686_24_gram1749_run : box27686_24_gram1747_right.bind (run row27686Orientation.signs 42 0x763263717631321063b996b8b39898b6617575a32173985395439671867154715371973176212130321086b998b6617587a375a385738173217398539543914387a175a1967195715471a3715371437197317621) = box27686_24_gram1749_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x763263717631321063b996b8b39898b6617575a32173985395439671867154715371973176212130321086b998b6617587a375a385738173217398539543914387a175a1967195715471a3715371437197317621 box27686_24_gram1749_run0_eq (box27686_24_gram1749_run32_eq)

def box27686_24_gram1749 : Tree 12 := .close 42 0x763263717631321063b996b8b39898b6617575a32173985395439671867154715371973176212130321086b998b6617587a375a385738173217398539543914387a175a1967195715471a3715371437197317621
private theorem box27686_24_gram1749_checked : box27686_24_gram1749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1747_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1749_run (by decide +kernel)

def box27686_24_gram1747 : Tree 12 := .split 34 0x61a5a62186212130321061a58573a2738273817387a182a1a621914021303210957475a3a2732173914390435471537140312130321043a787a375a32173a37153714371 1 7 (-43633568092963) box27686_24_gram1748 box27686_24_gram1749
private theorem box27686_24_gram1747_checked : box27686_24_gram1747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1746_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1747_run box27686_24_gram1747_left_eq box27686_24_gram1747_right_eq box27686_24_gram1748_checked box27686_24_gram1749_checked

private def box27686_24_gram1750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1746_right.bind (run row27686Orientation.signs 9 0x217387a1321021734031321087a32173a371))).map Grid.toRows)
private def box27686_24_gram1750_run0 : Option (Grid 12) := box27686_24_gram1750_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1750_run0_eq : (box27686_24_gram1746_right.bind (run row27686Orientation.signs 9 0x217387a1321021734031321087a32173a371)) = box27686_24_gram1750_run0 := by decide +kernel

private theorem box27686_24_gram1750_run : box27686_24_gram1746_right.bind (run row27686Orientation.signs 9 0x217387a1321021734031321087a32173a371) = box27686_24_gram1750_run0 :=
  box27686_24_gram1750_run0_eq

private def box27686_24_gram1750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1750_run0 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1750_left : Option (Grid 12) := box27686_24_gram1750_leftRows.map Grid.ofRows
private theorem box27686_24_gram1750_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1750_run0 0 0 1 7 (-43633568092963) false = box27686_24_gram1750_left := by decide +kernel

private def box27686_24_gram1750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1750_run0 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1750_right : Option (Grid 12) := box27686_24_gram1750_rightRows.map Grid.ofRows
private theorem box27686_24_gram1750_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1750_run0 0 0 1 7 (-43633568092963) true = box27686_24_gram1750_right := by decide +kernel

private def box27686_24_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1750_left.bind (run row27686Orientation.signs 21 0x96b898b69671867197317621984084a7617587a380a32173a0739143904375a1a471a371437170317621))).map Grid.toRows)
private def box27686_24_gram1751_run0 : Option (Grid 12) := box27686_24_gram1751_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1751_run0_eq : (box27686_24_gram1750_left.bind (run row27686Orientation.signs 21 0x96b898b69671867197317621984084a7617587a380a32173a0739143904375a1a471a371437170317621)) = box27686_24_gram1751_run0 := by decide +kernel

private theorem box27686_24_gram1751_run : box27686_24_gram1750_left.bind (run row27686Orientation.signs 21 0x96b898b69671867197317621984084a7617587a380a32173a0739143904375a1a471a371437170317621) = box27686_24_gram1751_run0 :=
  box27686_24_gram1751_run0_eq

def box27686_24_gram1751 : Tree 12 := .close 21 0x96b898b69671867197317621984084a7617587a380a32173a0739143904375a1a471a371437170317621
private theorem box27686_24_gram1751_checked : box27686_24_gram1751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1750_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1751_run (by decide +kernel)

private def box27686_24_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1750_right.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6987196718671637197317621617587a381732173914387a175a1a37143717621))).map Grid.toRows)
private def box27686_24_gram1752_run0 : Option (Grid 12) := box27686_24_gram1752_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1752_run0_eq : (box27686_24_gram1750_right.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6987196718671637197317621617587a381732173914387a175a1a37143717621)) = box27686_24_gram1752_run0 := by decide +kernel

private theorem box27686_24_gram1752_run : box27686_24_gram1750_right.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6987196718671637197317621617587a381732173914387a175a1a37143717621) = box27686_24_gram1752_run0 :=
  box27686_24_gram1752_run0_eq

def box27686_24_gram1752 : Tree 12 := .close 20 0x63b996b8b39898b6987196718671637197317621617587a381732173914387a175a1a37143717621
private theorem box27686_24_gram1752_checked : box27686_24_gram1752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1750_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1752_run (by decide +kernel)

def box27686_24_gram1750 : Tree 12 := .split 9 0x217387a1321021734031321087a32173a371 1 7 (-43633568092963) box27686_24_gram1751 box27686_24_gram1752
private theorem box27686_24_gram1750_checked : box27686_24_gram1750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1746_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1750_run box27686_24_gram1750_left_eq box27686_24_gram1750_right_eq box27686_24_gram1751_checked box27686_24_gram1752_checked

def box27686_24_gram1746 : Tree 12 := .split 1 0xa471 3 7 (36994971406360) box27686_24_gram1747 box27686_24_gram1750
private theorem box27686_24_gram1746_checked : box27686_24_gram1746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1742_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1746_run box27686_24_gram1746_left_eq box27686_24_gram1746_right_eq box27686_24_gram1747_checked box27686_24_gram1750_checked

def box27686_24_gram1742 : Tree 12 := .split 2 0x43717621 1 10 (128537770835581) box27686_24_gram1743 box27686_24_gram1746
private theorem box27686_24_gram1742_checked : box27686_24_gram1742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1741_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1742_run box27686_24_gram1742_left_eq box27686_24_gram1742_right_eq box27686_24_gram1743_checked box27686_24_gram1746_checked

private def box27686_24_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1741_right.bind (run row27686Orientation.signs 20 0x76212130321021303210617521739731213032102173213032102173914375a16471547143717621))).map Grid.toRows)
private def box27686_24_gram1753_run0 : Option (Grid 12) := box27686_24_gram1753_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1753_run0_eq : (box27686_24_gram1741_right.bind (run row27686Orientation.signs 20 0x76212130321021303210617521739731213032102173213032102173914375a16471547143717621)) = box27686_24_gram1753_run0 := by decide +kernel

private theorem box27686_24_gram1753_run : box27686_24_gram1741_right.bind (run row27686Orientation.signs 20 0x76212130321021303210617521739731213032102173213032102173914375a16471547143717621) = box27686_24_gram1753_run0 :=
  box27686_24_gram1753_run0_eq

private def box27686_24_gram1753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1753_run0 0 0 1 10 (128537770835581) false).map Grid.toRows)
private def box27686_24_gram1753_left : Option (Grid 12) := box27686_24_gram1753_leftRows.map Grid.ofRows
private theorem box27686_24_gram1753_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1753_run0 0 0 1 10 (128537770835581) false = box27686_24_gram1753_left := by decide +kernel

private def box27686_24_gram1753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1753_run0 0 0 1 10 (128537770835581) true).map Grid.toRows)
private def box27686_24_gram1753_right : Option (Grid 12) := box27686_24_gram1753_rightRows.map Grid.ofRows
private theorem box27686_24_gram1753_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1753_run0 0 0 1 10 (128537770835581) true = box27686_24_gram1753_right := by decide +kernel

private def box27686_24_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1753_left.bind (run row27686Orientation.signs 12 0x91405371403143a76175957487a387a175a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram1754_run0 : Option (Grid 12) := box27686_24_gram1754_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1754_run0_eq : (box27686_24_gram1753_left.bind (run row27686Orientation.signs 12 0x91405371403143a76175957487a387a175a154a1a471a371)) = box27686_24_gram1754_run0 := by decide +kernel

private theorem box27686_24_gram1754_run : box27686_24_gram1753_left.bind (run row27686Orientation.signs 12 0x91405371403143a76175957487a387a175a154a1a471a371) = box27686_24_gram1754_run0 :=
  box27686_24_gram1754_run0_eq

private def box27686_24_gram1754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1754_run0 0 0 3 7 (36994971406360) false).map Grid.toRows)
private def box27686_24_gram1754_left : Option (Grid 12) := box27686_24_gram1754_leftRows.map Grid.ofRows
private theorem box27686_24_gram1754_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1754_run0 0 0 3 7 (36994971406360) false = box27686_24_gram1754_left := by decide +kernel

private def box27686_24_gram1754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1754_run0 0 0 3 7 (36994971406360) true).map Grid.toRows)
private def box27686_24_gram1754_right : Option (Grid 12) := box27686_24_gram1754_rightRows.map Grid.ofRows
private theorem box27686_24_gram1754_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1754_run0 0 0 3 7 (36994971406360) true = box27686_24_gram1754_right := by decide +kernel

private def box27686_24_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1754_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193b783a673867361737632637186b963b996b8b39898b661a598a2b162a621862192a0a940964091402130321064a561a592a382a3a273827381732173a07391436072703282a164714031a6217621a02160212130321043a76175a97487a375a3a2732173a07397539543a37153719731))).map Grid.toRows)
private def box27686_24_gram1755_run0 : Option (Grid 12) := box27686_24_gram1755_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1755_run0_eq : (box27686_24_gram1754_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193b783a673867361737632637186b963b996b8b39898b661a598a2b162a621862192a0a940964091402130321064a561a592a382a3a273827381732173a07391436072703282a164714031a6217621a02160212130321043a76175a97487a375a3a2732173a07397539543a37153719731)) = box27686_24_gram1755_run0 := by decide +kernel

private def box27686_24_gram1755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1755_run0.bind (run row27686Orientation.signs 28 0x81b6b17661a5b193b783a673867361737632637186b963b996b8b39898b661a598a2b162a621862192a0a940964091402130321064a561a5))).map Grid.toRows)
private def box27686_24_gram1755_run32 : Option (Grid 12) := box27686_24_gram1755_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1755_run32_eq : (box27686_24_gram1755_run0.bind (run row27686Orientation.signs 28 0x81b6b17661a5b193b783a673867361737632637186b963b996b8b39898b661a598a2b162a621862192a0a940964091402130321064a561a5)) = box27686_24_gram1755_run32 := by decide +kernel

private theorem box27686_24_gram1755_run : box27686_24_gram1754_left.bind (run row27686Orientation.signs 60 0x81b6b17661a5b193b783a673867361737632637186b963b996b8b39898b661a598a2b162a621862192a0a940964091402130321064a561a592a382a3a273827381732173a07391436072703282a164714031a6217621a02160212130321043a76175a97487a375a3a2732173a07397539543a37153719731) = box27686_24_gram1755_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x81b6b17661a5b193b783a673867361737632637186b963b996b8b39898b661a598a2b162a621862192a0a940964091402130321064a561a592a382a3a273827381732173a07391436072703282a164714031a6217621a02160212130321043a76175a97487a375a3a2732173a07397539543a37153719731 box27686_24_gram1755_run0_eq (box27686_24_gram1755_run32_eq)

def box27686_24_gram1755 : Tree 12 := .close 60 0x81b6b17661a5b193b783a673867361737632637186b963b996b8b39898b661a598a2b162a621862192a0a940964091402130321064a561a592a382a3a273827381732173a07391436072703282a164714031a6217621a02160212130321043a76175a97487a375a3a2732173a07397539543a37153719731
private theorem box27686_24_gram1755_checked : box27686_24_gram1755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1754_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1755_run (by decide +kernel)

private def box27686_24_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1754_right.bind (run row27686Orientation.signs 32 0xa26552a3a673a2735263a653a382763263718261321086b963b996b8b39898b661a5817387a1a6218621984096402130321064a561a582a3a27381732173807384a26072703282a1647142314031a621762160212130321084a743a787a382a3a27382732173a37143717031))).map Grid.toRows)
private def box27686_24_gram1756_run0 : Option (Grid 12) := box27686_24_gram1756_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1756_run0_eq : (box27686_24_gram1754_right.bind (run row27686Orientation.signs 32 0xa26552a3a673a2735263a653a382763263718261321086b963b996b8b39898b661a5817387a1a6218621984096402130321064a561a582a3a27381732173807384a26072703282a1647142314031a621762160212130321084a743a787a382a3a27382732173a37143717031)) = box27686_24_gram1756_run0 := by decide +kernel

private def box27686_24_gram1756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1756_run0.bind (run row27686Orientation.signs 22 0xa26552a3a673a2735263a653a382763263718261321086b963b996b8b39898b661a5817387a1a62186219840))).map Grid.toRows)
private def box27686_24_gram1756_run32 : Option (Grid 12) := box27686_24_gram1756_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1756_run32_eq : (box27686_24_gram1756_run0.bind (run row27686Orientation.signs 22 0xa26552a3a673a2735263a653a382763263718261321086b963b996b8b39898b661a5817387a1a62186219840)) = box27686_24_gram1756_run32 := by decide +kernel

private theorem box27686_24_gram1756_run : box27686_24_gram1754_right.bind (run row27686Orientation.signs 54 0xa26552a3a673a2735263a653a382763263718261321086b963b996b8b39898b661a5817387a1a6218621984096402130321064a561a582a3a27381732173807384a26072703282a1647142314031a621762160212130321084a743a787a382a3a27382732173a37143717031) = box27686_24_gram1756_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xa26552a3a673a2735263a653a382763263718261321086b963b996b8b39898b661a5817387a1a6218621984096402130321064a561a582a3a27381732173807384a26072703282a1647142314031a621762160212130321084a743a787a382a3a27382732173a37143717031 box27686_24_gram1756_run0_eq (box27686_24_gram1756_run32_eq)

def box27686_24_gram1756 : Tree 12 := .close 54 0xa26552a3a673a2735263a653a382763263718261321086b963b996b8b39898b661a5817387a1a6218621984096402130321064a561a582a3a27381732173807384a26072703282a1647142314031a621762160212130321084a743a787a382a3a27382732173a37143717031
private theorem box27686_24_gram1756_checked : box27686_24_gram1756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1754_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1756_run (by decide +kernel)

def box27686_24_gram1754 : Tree 12 := .split 12 0x91405371403143a76175957487a387a175a154a1a471a371 3 7 (36994971406360) box27686_24_gram1755 box27686_24_gram1756
private theorem box27686_24_gram1754_checked : box27686_24_gram1754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1753_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1754_run box27686_24_gram1754_left_eq box27686_24_gram1754_right_eq box27686_24_gram1755_checked box27686_24_gram1756_checked

private def box27686_24_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1753_right.bind (run row27686Orientation.signs 20 0x75a3b162647153716021a94091404031a02143a76175a974a273a07387a175a164a154a1a371a621))).map Grid.toRows)
private def box27686_24_gram1757_run0 : Option (Grid 12) := box27686_24_gram1757_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1757_run0_eq : (box27686_24_gram1753_right.bind (run row27686Orientation.signs 20 0x75a3b162647153716021a94091404031a02143a76175a974a273a07387a175a164a154a1a371a621)) = box27686_24_gram1757_run0 := by decide +kernel

private theorem box27686_24_gram1757_run : box27686_24_gram1753_right.bind (run row27686Orientation.signs 20 0x75a3b162647153716021a94091404031a02143a76175a974a273a07387a175a164a154a1a371a621) = box27686_24_gram1757_run0 :=
  box27686_24_gram1757_run0_eq

private def box27686_24_gram1757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1757_run0 0 0 3 7 (36994971406360) false).map Grid.toRows)
private def box27686_24_gram1757_left : Option (Grid 12) := box27686_24_gram1757_leftRows.map Grid.ofRows
private theorem box27686_24_gram1757_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1757_run0 0 0 3 7 (36994971406360) false = box27686_24_gram1757_left := by decide +kernel

private def box27686_24_gram1757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1757_run0 0 0 3 7 (36994971406360) true).map Grid.toRows)
private def box27686_24_gram1757_right : Option (Grid 12) := box27686_24_gram1757_rightRows.map Grid.ofRows
private theorem box27686_24_gram1757_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1757_run0 0 0 3 7 (36994971406360) true = box27686_24_gram1757_right := by decide +kernel

private def box27686_24_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1757_left.bind (run row27686Orientation.signs 32 0xb764b493b76376537632b781b371637176212130321063b9b17661a5b3756175b79475a3b193b78381739143b381b57153719731a6217621964091402130321043a7b1766475b1756175b79487a375a390a3b7832173a073a072607276327032a3716371537197317031))).map Grid.toRows)
private def box27686_24_gram1758_run0 : Option (Grid 12) := box27686_24_gram1758_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1758_run0_eq : (box27686_24_gram1757_left.bind (run row27686Orientation.signs 32 0xb764b493b76376537632b781b371637176212130321063b9b17661a5b3756175b79475a3b193b78381739143b381b57153719731a6217621964091402130321043a7b1766475b1756175b79487a375a390a3b7832173a073a072607276327032a3716371537197317031)) = box27686_24_gram1758_run0 := by decide +kernel

private def box27686_24_gram1758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1758_run0.bind (run row27686Orientation.signs 21 0xb764b493b76376537632b781b371637176212130321063b9b17661a5b3756175b79475a3b193b7838173))).map Grid.toRows)
private def box27686_24_gram1758_run32 : Option (Grid 12) := box27686_24_gram1758_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1758_run32_eq : (box27686_24_gram1758_run0.bind (run row27686Orientation.signs 21 0xb764b493b76376537632b781b371637176212130321063b9b17661a5b3756175b79475a3b193b7838173)) = box27686_24_gram1758_run32 := by decide +kernel

private theorem box27686_24_gram1758_run : box27686_24_gram1757_left.bind (run row27686Orientation.signs 53 0xb764b493b76376537632b781b371637176212130321063b9b17661a5b3756175b79475a3b193b78381739143b381b57153719731a6217621964091402130321043a7b1766475b1756175b79487a375a390a3b7832173a073a072607276327032a3716371537197317031) = box27686_24_gram1758_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb764b493b76376537632b781b371637176212130321063b9b17661a5b3756175b79475a3b193b78381739143b381b57153719731a6217621964091402130321043a7b1766475b1756175b79487a375a390a3b7832173a073a072607276327032a3716371537197317031 box27686_24_gram1758_run0_eq (box27686_24_gram1758_run32_eq)

def box27686_24_gram1758 : Tree 12 := .close 53 0xb764b493b76376537632b781b371637176212130321063b9b17661a5b3756175b79475a3b193b78381739143b381b57153719731a6217621964091402130321043a7b1766475b1756175b79487a375a390a3b7832173a073a072607276327032a3716371537197317031
private theorem box27686_24_gram1758_checked : box27686_24_gram1758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1757_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1758_run (by decide +kernel)

private def box27686_24_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1757_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b2838273b371b375957475a3b193b7835273b381b5715371b17661a5b79481739731a62176219140403143a7b175617587a3b783a2739143a3714371))).map Grid.toRows)
private def box27686_24_gram1759_run0 : Option (Grid 12) := box27686_24_gram1759_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1759_run0_eq : (box27686_24_gram1757_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b2838273b371b375957475a3b193b7835273b381b5715371b17661a5b79481739731a62176219140403143a7b175617587a3b783a2739143a3714371)) = box27686_24_gram1759_run0 := by decide +kernel

private def box27686_24_gram1759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1759_run0.bind (run row27686Orientation.signs 2 0x21b6b265))).map Grid.toRows)
private def box27686_24_gram1759_run32 : Option (Grid 12) := box27686_24_gram1759_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1759_run32_eq : (box27686_24_gram1759_run0.bind (run row27686Orientation.signs 2 0x21b6b265)) = box27686_24_gram1759_run32 := by decide +kernel

private theorem box27686_24_gram1759_run : box27686_24_gram1757_right.bind (run row27686Orientation.signs 34 0x21b6b265b593b193b2838273b371b375957475a3b193b7835273b381b5715371b17661a5b79481739731a62176219140403143a7b175617587a3b783a2739143a3714371) = box27686_24_gram1759_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x21b6b265b593b193b2838273b371b375957475a3b193b7835273b381b5715371b17661a5b79481739731a62176219140403143a7b175617587a3b783a2739143a3714371 box27686_24_gram1759_run0_eq (box27686_24_gram1759_run32_eq)

def box27686_24_gram1759 : Tree 12 := .close 34 0x21b6b265b593b193b2838273b371b375957475a3b193b7835273b381b5715371b17661a5b79481739731a62176219140403143a7b175617587a3b783a2739143a3714371
private theorem box27686_24_gram1759_checked : box27686_24_gram1759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1757_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1759_run (by decide +kernel)

def box27686_24_gram1757 : Tree 12 := .split 20 0x75a3b162647153716021a94091404031a02143a76175a974a273a07387a175a164a154a1a371a621 3 7 (36994971406360) box27686_24_gram1758 box27686_24_gram1759
private theorem box27686_24_gram1757_checked : box27686_24_gram1757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1753_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1757_run box27686_24_gram1757_left_eq box27686_24_gram1757_right_eq box27686_24_gram1758_checked box27686_24_gram1759_checked

def box27686_24_gram1753 : Tree 12 := .split 20 0x76212130321021303210617521739731213032102173213032102173914375a16471547143717621 1 10 (128537770835581) box27686_24_gram1754 box27686_24_gram1757
private theorem box27686_24_gram1753_checked : box27686_24_gram1753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1741_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1753_run box27686_24_gram1753_left_eq box27686_24_gram1753_right_eq box27686_24_gram1754_checked box27686_24_gram1757_checked

def box27686_24_gram1741 : Tree 12 := .split 23 0x61a5a62161a5a6212130321061a5a2732173a6212130321061a52173a62121303210a27321732130321043a7a371 1 7 (-37951765890128) box27686_24_gram1742 box27686_24_gram1753
theorem box27686_24_gram1741_checked : box27686_24_gram1741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1729_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1741_run box27686_24_gram1741_left_eq box27686_24_gram1741_right_eq box27686_24_gram1742_checked box27686_24_gram1753_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

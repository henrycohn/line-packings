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
private def box27686_21_gram1795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1643_right.bind (run row27686Orientation.signs 12 0x32102130321054a1a17575a3754132a7a27354a1a471a351))).map Grid.toRows)
private def box27686_21_gram1795_run0 : Option (Grid 12) := box27686_21_gram1795_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1795_run0_eq : (box27686_21_gram1643_right.bind (run row27686Orientation.signs 12 0x32102130321054a1a17575a3754132a7a27354a1a471a351)) = box27686_21_gram1795_run0 := by decide +kernel

private theorem box27686_21_gram1795_run : box27686_21_gram1643_right.bind (run row27686Orientation.signs 12 0x32102130321054a1a17575a3754132a7a27354a1a471a351) = box27686_21_gram1795_run0 :=
  box27686_21_gram1795_run0_eq

private def box27686_21_gram1795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1795_run0 0 0 3 7 (89197175071735) false).map Grid.toRows)
private def box27686_21_gram1795_left : Option (Grid 12) := box27686_21_gram1795_leftRows.map Grid.ofRows
private theorem box27686_21_gram1795_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1795_run0 0 0 3 7 (89197175071735) false = box27686_21_gram1795_left := by decide +kernel

private def box27686_21_gram1795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1795_run0 0 0 3 7 (89197175071735) true).map Grid.toRows)
private def box27686_21_gram1795_right : Option (Grid 12) := box27686_21_gram1795_rightRows.map Grid.ofRows
private theorem box27686_21_gram1795_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1795_run0 0 0 3 7 (89197175071735) true = box27686_21_gram1795_right := by decide +kernel

private def box27686_21_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1795_left.bind (run row27686Orientation.signs 4 0x327070a2a0317031))).map Grid.toRows)
private def box27686_21_gram1796_run0 : Option (Grid 12) := box27686_21_gram1796_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1796_run0_eq : (box27686_21_gram1795_left.bind (run row27686Orientation.signs 4 0x327070a2a0317031)) = box27686_21_gram1796_run0 := by decide +kernel

private theorem box27686_21_gram1796_run : box27686_21_gram1795_left.bind (run row27686Orientation.signs 4 0x327070a2a0317031) = box27686_21_gram1796_run0 :=
  box27686_21_gram1796_run0_eq

private def box27686_21_gram1796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1796_run0 0 0 1 7 (-49624537109871) false).map Grid.toRows)
private def box27686_21_gram1796_left : Option (Grid 12) := box27686_21_gram1796_leftRows.map Grid.ofRows
private theorem box27686_21_gram1796_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1796_run0 0 0 1 7 (-49624537109871) false = box27686_21_gram1796_left := by decide +kernel

private def box27686_21_gram1796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1796_run0 0 0 1 7 (-49624537109871) true).map Grid.toRows)
private def box27686_21_gram1796_right : Option (Grid 12) := box27686_21_gram1796_rightRows.map Grid.ofRows
private theorem box27686_21_gram1796_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1796_run0 0 0 1 7 (-49624537109871) true = box27686_21_gram1796_right := by decide +kernel

private theorem box27686_21_gram1797_run : box27686_21_gram1796_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1796_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1796_left

private def box27686_21_gram1797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1796_left 0 0 1 10 (176761776482476) false).map Grid.toRows)
private def box27686_21_gram1797_left : Option (Grid 12) := box27686_21_gram1797_leftRows.map Grid.ofRows
private theorem box27686_21_gram1797_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1796_left 0 0 1 10 (176761776482476) false = box27686_21_gram1797_left := by decide +kernel

private def box27686_21_gram1797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1796_left 0 0 1 10 (176761776482476) true).map Grid.toRows)
private def box27686_21_gram1797_right : Option (Grid 12) := box27686_21_gram1797_rightRows.map Grid.ofRows
private theorem box27686_21_gram1797_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1796_left 0 0 1 10 (176761776482476) true = box27686_21_gram1797_right := by decide +kernel

private def box27686_21_gram1798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1797_left.bind (run row27686Orientation.signs 12 0x2130327032a7a3517051534143a7507370a275a154a1a031))).map Grid.toRows)
private def box27686_21_gram1798_run0 : Option (Grid 12) := box27686_21_gram1798_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1798_run0_eq : (box27686_21_gram1797_left.bind (run row27686Orientation.signs 12 0x2130327032a7a3517051534143a7507370a275a154a1a031)) = box27686_21_gram1798_run0 := by decide +kernel

private theorem box27686_21_gram1798_run : box27686_21_gram1797_left.bind (run row27686Orientation.signs 12 0x2130327032a7a3517051534143a7507370a275a154a1a031) = box27686_21_gram1798_run0 :=
  box27686_21_gram1798_run0_eq

private def box27686_21_gram1798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1798_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram1798_left : Option (Grid 12) := box27686_21_gram1798_leftRows.map Grid.ofRows
private theorem box27686_21_gram1798_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1798_run0 0 0 3 7 (77331724767431) false = box27686_21_gram1798_left := by decide +kernel

private def box27686_21_gram1798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1798_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram1798_right : Option (Grid 12) := box27686_21_gram1798_rightRows.map Grid.ofRows
private theorem box27686_21_gram1798_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1798_run0 0 0 3 7 (77331724767431) true = box27686_21_gram1798_right := by decide +kernel

private def box27686_21_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1798_left.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a2732130321021a7a27332a02130321032a721a7a273a072a37170313270))).map Grid.toRows)
private def box27686_21_gram1799_run0 : Option (Grid 12) := box27686_21_gram1799_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1799_run0_eq : (box27686_21_gram1798_left.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a2732130321021a7a27332a02130321032a721a7a273a072a37170313270)) = box27686_21_gram1799_run0 := by decide +kernel

private theorem box27686_21_gram1799_run : box27686_21_gram1798_left.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a2732130321021a7a27332a02130321032a721a7a273a072a37170313270) = box27686_21_gram1799_run0 :=
  box27686_21_gram1799_run0_eq

def box27686_21_gram1799 : Tree 12 := .close 24 0x312032a721a7a273a372a3212130321021a7a2732130321021a7a27332a02130321032a721a7a273a072a37170313270
private theorem box27686_21_gram1799_checked : box27686_21_gram1799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1798_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1799_run (by decide +kernel)

private def box27686_21_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1798_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a3212130321021a7a2733271213032a7a273a371))).map Grid.toRows)
private def box27686_21_gram1800_run0 : Option (Grid 12) := box27686_21_gram1800_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1800_run0_eq : (box27686_21_gram1798_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a3212130321021a7a2733271213032a7a273a371)) = box27686_21_gram1800_run0 := by decide +kernel

private theorem box27686_21_gram1800_run : box27686_21_gram1798_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a3212130321021a7a2733271213032a7a273a371) = box27686_21_gram1800_run0 :=
  box27686_21_gram1800_run0_eq

def box27686_21_gram1800 : Tree 12 := .close 14 0x321032a721a7a273a3212130321021a7a2733271213032a7a273a371
private theorem box27686_21_gram1800_checked : box27686_21_gram1800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1798_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1800_run (by decide +kernel)

def box27686_21_gram1798 : Tree 12 := .split 12 0x2130327032a7a3517051534143a7507370a275a154a1a031 3 7 (77331724767431) box27686_21_gram1799 box27686_21_gram1800
private theorem box27686_21_gram1798_checked : box27686_21_gram1798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1797_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1798_run box27686_21_gram1798_left_eq box27686_21_gram1798_right_eq box27686_21_gram1799_checked box27686_21_gram1800_checked

private def box27686_21_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1797_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram1801_run0 : Option (Grid 12) := box27686_21_gram1801_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1801_run0_eq : (box27686_21_gram1797_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram1801_run0 := by decide +kernel

private theorem box27686_21_gram1801_run : box27686_21_gram1797_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram1801_run0 :=
  box27686_21_gram1801_run0_eq

def box27686_21_gram1801 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram1801_checked : box27686_21_gram1801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1797_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1801_run (by decide +kernel)

def box27686_21_gram1797 : Tree 12 := .split 0 0x0 1 10 (176761776482476) box27686_21_gram1798 box27686_21_gram1801
private theorem box27686_21_gram1797_checked : box27686_21_gram1797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1796_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1797_run box27686_21_gram1797_left_eq box27686_21_gram1797_right_eq box27686_21_gram1798_checked box27686_21_gram1801_checked

private def box27686_21_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1796_right.bind (run row27686Orientation.signs 15 0x321032a721a7a273a37132a02130321032a721a771a5a273a072a3717031))).map Grid.toRows)
private def box27686_21_gram1802_run0 : Option (Grid 12) := box27686_21_gram1802_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1802_run0_eq : (box27686_21_gram1796_right.bind (run row27686Orientation.signs 15 0x321032a721a7a273a37132a02130321032a721a771a5a273a072a3717031)) = box27686_21_gram1802_run0 := by decide +kernel

private theorem box27686_21_gram1802_run : box27686_21_gram1796_right.bind (run row27686Orientation.signs 15 0x321032a721a7a273a37132a02130321032a721a771a5a273a072a3717031) = box27686_21_gram1802_run0 :=
  box27686_21_gram1802_run0_eq

def box27686_21_gram1802 : Tree 12 := .close 15 0x321032a721a7a273a37132a02130321032a721a771a5a273a072a3717031
private theorem box27686_21_gram1802_checked : box27686_21_gram1802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1796_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1802_run (by decide +kernel)

def box27686_21_gram1796 : Tree 12 := .split 4 0x327070a2a0317031 1 7 (-49624537109871) box27686_21_gram1797 box27686_21_gram1802
private theorem box27686_21_gram1796_checked : box27686_21_gram1796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1795_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1796_run box27686_21_gram1796_left_eq box27686_21_gram1796_right_eq box27686_21_gram1797_checked box27686_21_gram1802_checked

private def box27686_21_gram1803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1795_right.bind (run row27686Orientation.signs 32 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a27352732130321032a775a3a3515341213043a732a7a273))).map Grid.toRows)
private def box27686_21_gram1803_run0 : Option (Grid 12) := box27686_21_gram1803_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1803_run0_eq : (box27686_21_gram1795_right.bind (run row27686Orientation.signs 32 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a27352732130321032a775a3a3515341213043a732a7a273)) = box27686_21_gram1803_run0 := by decide +kernel

private def box27686_21_gram1803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1803_run0.bind (run row27686Orientation.signs 32 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3))).map Grid.toRows)
private def box27686_21_gram1803_run32 : Option (Grid 12) := box27686_21_gram1803_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1803_run32_eq : (box27686_21_gram1803_run0.bind (run row27686Orientation.signs 32 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3)) = box27686_21_gram1803_run32 := by decide +kernel

private def box27686_21_gram1803_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1803_run32.bind (run row27686Orientation.signs 13 0x32a775a352a3a273a35153212130321032a752a3a273a3515321))).map Grid.toRows)
private def box27686_21_gram1803_run64 : Option (Grid 12) := box27686_21_gram1803_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1803_run64_eq : (box27686_21_gram1803_run32.bind (run row27686Orientation.signs 13 0x32a775a352a3a273a35153212130321032a752a3a273a3515321)) = box27686_21_gram1803_run64 := by decide +kernel

private theorem box27686_21_gram1803_run : box27686_21_gram1795_right.bind (run row27686Orientation.signs 77 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a27352732130321032a775a3a3515341213043a732a7a273) = box27686_21_gram1803_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a27352732130321032a775a3a3515341213043a732a7a273 box27686_21_gram1803_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3 box27686_21_gram1803_run32_eq (box27686_21_gram1803_run64_eq))

private def box27686_21_gram1803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1803_run64 0 0 1 7 (-49868132519837) false).map Grid.toRows)
private def box27686_21_gram1803_left : Option (Grid 12) := box27686_21_gram1803_leftRows.map Grid.ofRows
private theorem box27686_21_gram1803_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1803_run64 0 0 1 7 (-49868132519837) false = box27686_21_gram1803_left := by decide +kernel

private def box27686_21_gram1803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1803_run64 0 0 1 7 (-49868132519837) true).map Grid.toRows)
private def box27686_21_gram1803_right : Option (Grid 12) := box27686_21_gram1803_rightRows.map Grid.ofRows
private theorem box27686_21_gram1803_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1803_run64 0 0 1 7 (-49868132519837) true = box27686_21_gram1803_right := by decide +kernel

private def box27686_21_gram1804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1803_left.bind (run row27686Orientation.signs 26 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a775a3a2735271a351532121303210))).map Grid.toRows)
private def box27686_21_gram1804_run0 : Option (Grid 12) := box27686_21_gram1804_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1804_run0_eq : (box27686_21_gram1803_left.bind (run row27686Orientation.signs 26 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a775a3a2735271a351532121303210)) = box27686_21_gram1804_run0 := by decide +kernel

private theorem box27686_21_gram1804_run : box27686_21_gram1803_left.bind (run row27686Orientation.signs 26 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a775a3a2735271a351532121303210) = box27686_21_gram1804_run0 :=
  box27686_21_gram1804_run0_eq

def box27686_21_gram1804 : Tree 12 := .close 26 0x321032a721a7a273a372a35153212130321032a721a7a2735271a35153212130321032a721a775a3a2735271a351532121303210
private theorem box27686_21_gram1804_checked : box27686_21_gram1804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1803_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1804_run (by decide +kernel)

private def box27686_21_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1803_right.bind (run row27686Orientation.signs 3 0x10a3a3723271))).map Grid.toRows)
private def box27686_21_gram1805_run0 : Option (Grid 12) := box27686_21_gram1805_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1805_run0_eq : (box27686_21_gram1803_right.bind (run row27686Orientation.signs 3 0x10a3a3723271)) = box27686_21_gram1805_run0 := by decide +kernel

private theorem box27686_21_gram1805_run : box27686_21_gram1803_right.bind (run row27686Orientation.signs 3 0x10a3a3723271) = box27686_21_gram1805_run0 :=
  box27686_21_gram1805_run0_eq

def box27686_21_gram1805 : Tree 12 := .close 3 0x10a3a3723271
private theorem box27686_21_gram1805_checked : box27686_21_gram1805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1803_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1805_run (by decide +kernel)

def box27686_21_gram1803 : Tree 12 := .split 77 0x32a775a352a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a752a3a273a35153212130321032a7a27352732130321032a775a3a3515341213043a732a7a273 1 7 (-49868132519837) box27686_21_gram1804 box27686_21_gram1805
private theorem box27686_21_gram1803_checked : box27686_21_gram1803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1795_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1803_run box27686_21_gram1803_left_eq box27686_21_gram1803_right_eq box27686_21_gram1804_checked box27686_21_gram1805_checked

def box27686_21_gram1795 : Tree 12 := .split 12 0x32102130321054a1a17575a3754132a7a27354a1a471a351 3 7 (89197175071735) box27686_21_gram1796 box27686_21_gram1803
theorem box27686_21_gram1795_checked : box27686_21_gram1795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1643_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1795_run box27686_21_gram1795_left_eq box27686_21_gram1795_right_eq box27686_21_gram1796_checked box27686_21_gram1803_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

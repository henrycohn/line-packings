module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Box15.Bounds

/-! # Gram checks for row 10544 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10544_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram0_right.bind (run row10544Orientation.signs 15 0x7183814343104031431040314310879440317480431075a8648740314310))).map Grid.toRows)
private def box10544_15_gram24_run0 : Option (Grid 12) := box10544_15_gram24_run0Rows.map Grid.ofRows
private theorem box10544_15_gram24_run0_eq : (box10544_15_gram0_right.bind (run row10544Orientation.signs 15 0x7183814343104031431040314310879440317480431075a8648740314310)) = box10544_15_gram24_run0 := by decide +kernel

private theorem box10544_15_gram24_run : box10544_15_gram0_right.bind (run row10544Orientation.signs 15 0x7183814343104031431040314310879440317480431075a8648740314310) = box10544_15_gram24_run0 :=
  box10544_15_gram24_run0_eq

private def box10544_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram24_run0 0 0 4 7 (-83014791492311) false).map Grid.toRows)
private def box10544_15_gram24_left : Option (Grid 12) := box10544_15_gram24_leftRows.map Grid.ofRows
private theorem box10544_15_gram24_left_eq : splitChild? row10544Orientation.signs box10544_15_gram24_run0 0 0 4 7 (-83014791492311) false = box10544_15_gram24_left := by decide +kernel

private def box10544_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram24_run0 0 0 4 7 (-83014791492311) true).map Grid.toRows)
private def box10544_15_gram24_right : Option (Grid 12) := box10544_15_gram24_rightRows.map Grid.ofRows
private theorem box10544_15_gram24_right_eq : splitChild? row10544Orientation.signs box10544_15_gram24_run0 0 0 4 7 (-83014791492311) true = box10544_15_gram24_right := by decide +kernel

private def box10544_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram24_left.bind (run row10544Orientation.signs 1 0x9487))).map Grid.toRows)
private def box10544_15_gram25_run0 : Option (Grid 12) := box10544_15_gram25_run0Rows.map Grid.ofRows
private theorem box10544_15_gram25_run0_eq : (box10544_15_gram24_left.bind (run row10544Orientation.signs 1 0x9487)) = box10544_15_gram25_run0 := by decide +kernel

private theorem box10544_15_gram25_run : box10544_15_gram24_left.bind (run row10544Orientation.signs 1 0x9487) = box10544_15_gram25_run0 :=
  box10544_15_gram25_run0_eq

def box10544_15_gram25 : Tree 12 := .close 1 0x9487
private theorem box10544_15_gram25_checked : box10544_15_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box10544_15_gram25_run (by decide +kernel)

private def box10544_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram24_right.bind (run row10544Orientation.signs 27 0x75b8b6a7649885b7a6b57265ba8375b885b7a3b7b6a786a7a6b575b8b3a885b7b6a7a6b5ba6575b885b765a7ba87a687b38787949784))).map Grid.toRows)
private def box10544_15_gram26_run0 : Option (Grid 12) := box10544_15_gram26_run0Rows.map Grid.ofRows
private theorem box10544_15_gram26_run0_eq : (box10544_15_gram24_right.bind (run row10544Orientation.signs 27 0x75b8b6a7649885b7a6b57265ba8375b885b7a3b7b6a786a7a6b575b8b3a885b7b6a7a6b5ba6575b885b765a7ba87a687b38787949784)) = box10544_15_gram26_run0 := by decide +kernel

private theorem box10544_15_gram26_run : box10544_15_gram24_right.bind (run row10544Orientation.signs 27 0x75b8b6a7649885b7a6b57265ba8375b885b7a3b7b6a786a7a6b575b8b3a885b7b6a7a6b5ba6575b885b765a7ba87a687b38787949784) = box10544_15_gram26_run0 :=
  box10544_15_gram26_run0_eq

private def box10544_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram26_run0 0 0 4 7 (-56445581722957) false).map Grid.toRows)
private def box10544_15_gram26_left : Option (Grid 12) := box10544_15_gram26_leftRows.map Grid.ofRows
private theorem box10544_15_gram26_left_eq : splitChild? row10544Orientation.signs box10544_15_gram26_run0 0 0 4 7 (-56445581722957) false = box10544_15_gram26_left := by decide +kernel

private def box10544_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram26_run0 0 0 4 7 (-56445581722957) true).map Grid.toRows)
private def box10544_15_gram26_right : Option (Grid 12) := box10544_15_gram26_rightRows.map Grid.ofRows
private theorem box10544_15_gram26_right_eq : splitChild? row10544Orientation.signs box10544_15_gram26_run0 0 0 4 7 (-56445581722957) true = box10544_15_gram26_right := by decide +kernel

private def box10544_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram26_left.bind (run row10544Orientation.signs 32 0x409880948073906270429271427140312130321043b972a821974296b9867265869460847183827392712130321075b86498b6a765a72197ba87a6876487b38787949784867481749271))).map Grid.toRows)
private def box10544_15_gram27_run0 : Option (Grid 12) := box10544_15_gram27_run0Rows.map Grid.ofRows
private theorem box10544_15_gram27_run0_eq : (box10544_15_gram26_left.bind (run row10544Orientation.signs 32 0x409880948073906270429271427140312130321043b972a821974296b9867265869460847183827392712130321075b86498b6a765a72197ba87a6876487b38787949784867481749271)) = box10544_15_gram27_run0 := by decide +kernel

private def box10544_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram27_run0.bind (run row10544Orientation.signs 5 0x40988094807390627042))).map Grid.toRows)
private def box10544_15_gram27_run32 : Option (Grid 12) := box10544_15_gram27_run32Rows.map Grid.ofRows
private theorem box10544_15_gram27_run32_eq : (box10544_15_gram27_run0.bind (run row10544Orientation.signs 5 0x40988094807390627042)) = box10544_15_gram27_run32 := by decide +kernel

private theorem box10544_15_gram27_run : box10544_15_gram26_left.bind (run row10544Orientation.signs 37 0x409880948073906270429271427140312130321043b972a821974296b9867265869460847183827392712130321075b86498b6a765a72197ba87a6876487b38787949784867481749271) = box10544_15_gram27_run32 :=
  run_from_eq row10544Orientation.signs 32 5 0x409880948073906270429271427140312130321043b972a821974296b9867265869460847183827392712130321075b86498b6a765a72197ba87a6876487b38787949784867481749271 box10544_15_gram27_run0_eq (box10544_15_gram27_run32_eq)

def box10544_15_gram27 : Tree 12 := .close 37 0x409880948073906270429271427140312130321043b972a821974296b9867265869460847183827392712130321075b86498b6a765a72197ba87a6876487b38787949784867481749271
private theorem box10544_15_gram27_checked : box10544_15_gram27.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box10544_15_gram27_run (by decide +kernel)

private def box10544_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram26_right.bind (run row10544Orientation.signs 32 0x90744073974370434391709140314380913093104310409890848073906270919271903140312130321072a821979174709371838273814390624391927190313240213072a8a8b742a742b6ba657265608491748273324075b8649885b7b6a786a765a742a7a68742b6a6b5726587949784ba74))).map Grid.toRows)
private def box10544_15_gram28_run0 : Option (Grid 12) := box10544_15_gram28_run0Rows.map Grid.ofRows
private theorem box10544_15_gram28_run0_eq : (box10544_15_gram26_right.bind (run row10544Orientation.signs 32 0x90744073974370434391709140314380913093104310409890848073906270919271903140312130321072a821979174709371838273814390624391927190313240213072a8a8b742a742b6ba657265608491748273324075b8649885b7b6a786a765a742a7a68742b6a6b5726587949784ba74)) = box10544_15_gram28_run0 := by decide +kernel

private def box10544_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_gram28_run0.bind (run row10544Orientation.signs 26 0x90744073974370434391709140314380913093104310409890848073906270919271903140312130321072a82197917470937183))).map Grid.toRows)
private def box10544_15_gram28_run32 : Option (Grid 12) := box10544_15_gram28_run32Rows.map Grid.ofRows
private theorem box10544_15_gram28_run32_eq : (box10544_15_gram28_run0.bind (run row10544Orientation.signs 26 0x90744073974370434391709140314380913093104310409890848073906270919271903140312130321072a82197917470937183)) = box10544_15_gram28_run32 := by decide +kernel

private theorem box10544_15_gram28_run : box10544_15_gram26_right.bind (run row10544Orientation.signs 58 0x90744073974370434391709140314380913093104310409890848073906270919271903140312130321072a821979174709371838273814390624391927190313240213072a8a8b742a742b6ba657265608491748273324075b8649885b7b6a786a765a742a7a68742b6a6b5726587949784ba74) = box10544_15_gram28_run32 :=
  run_from_eq row10544Orientation.signs 32 26 0x90744073974370434391709140314380913093104310409890848073906270919271903140312130321072a821979174709371838273814390624391927190313240213072a8a8b742a742b6ba657265608491748273324075b8649885b7b6a786a765a742a7a68742b6a6b5726587949784ba74 box10544_15_gram28_run0_eq (box10544_15_gram28_run32_eq)

def box10544_15_gram28 : Tree 12 := .close 58 0x90744073974370434391709140314380913093104310409890848073906270919271903140312130321072a821979174709371838273814390624391927190313240213072a8a8b742a742b6ba657265608491748273324075b8649885b7b6a786a765a742a7a68742b6a6b5726587949784ba74
private theorem box10544_15_gram28_checked : box10544_15_gram28.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box10544_15_gram28_run (by decide +kernel)

def box10544_15_gram26 : Tree 12 := .split 27 0x75b8b6a7649885b7a6b57265ba8375b885b7a3b7b6a786a7a6b575b8b3a885b7b6a7a6b5ba6575b885b765a7ba87a687b38787949784 4 7 (-56445581722957) box10544_15_gram27 box10544_15_gram28
private theorem box10544_15_gram26_checked : box10544_15_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box10544_15_gram26_run box10544_15_gram26_left_eq box10544_15_gram26_right_eq box10544_15_gram27_checked box10544_15_gram28_checked

def box10544_15_gram24 : Tree 12 := .split 15 0x7183814343104031431040314310879440317480431075a8648740314310 4 7 (-83014791492311) box10544_15_gram25 box10544_15_gram26
theorem box10544_15_gram24_checked : box10544_15_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_15_gram24_run box10544_15_gram24_left_eq box10544_15_gram24_right_eq box10544_15_gram25_checked box10544_15_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

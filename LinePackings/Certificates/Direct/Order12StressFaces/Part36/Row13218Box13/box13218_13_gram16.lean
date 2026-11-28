module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box13.Bounds

/-! # Gram checks for row 13218 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13218_13_gram16_run : box13218_13_gram0_right.bind (run row13218Orientation.signs 0 0x0) = box13218_13_gram0_right :=
  run_from_zero row13218Orientation.signs 0 box13218_13_gram0_right

private def box13218_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram0_right 0 0 1 9 (120321873988820) false).map Grid.toRows)
private def box13218_13_gram16_left : Option (Grid 12) := box13218_13_gram16_leftRows.map Grid.ofRows
private theorem box13218_13_gram16_left_eq : splitChild? row13218Orientation.signs box13218_13_gram0_right 0 0 1 9 (120321873988820) false = box13218_13_gram16_left := by decide +kernel

private def box13218_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram0_right 0 0 1 9 (120321873988820) true).map Grid.toRows)
private def box13218_13_gram16_right : Option (Grid 12) := box13218_13_gram16_rightRows.map Grid.ofRows
private theorem box13218_13_gram16_right_eq : splitChild? row13218Orientation.signs box13218_13_gram0_right 0 0 1 9 (120321873988820) true = box13218_13_gram16_right := by decide +kernel

private def box13218_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram16_left.bind (run row13218Orientation.signs 8 0x91839321213032102195519851b4b194))).map Grid.toRows)
private def box13218_13_gram17_run0 : Option (Grid 12) := box13218_13_gram17_run0Rows.map Grid.ofRows
private theorem box13218_13_gram17_run0_eq : (box13218_13_gram16_left.bind (run row13218Orientation.signs 8 0x91839321213032102195519851b4b194)) = box13218_13_gram17_run0 := by decide +kernel

private theorem box13218_13_gram17_run : box13218_13_gram16_left.bind (run row13218Orientation.signs 8 0x91839321213032102195519851b4b194) = box13218_13_gram17_run0 :=
  box13218_13_gram17_run0_eq

def box13218_13_gram17 : Tree 12 := .close 8 0x91839321213032102195519851b4b194
private theorem box13218_13_gram17_checked : box13218_13_gram17.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box13218_13_gram17_run (by decide +kernel)

private theorem box13218_13_gram18_run : box13218_13_gram16_right.bind (run row13218Orientation.signs 0 0x0) = box13218_13_gram16_right :=
  run_from_zero row13218Orientation.signs 0 box13218_13_gram16_right

private def box13218_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram16_right 0 0 1 8 (164640929912196) false).map Grid.toRows)
private def box13218_13_gram18_left : Option (Grid 12) := box13218_13_gram18_leftRows.map Grid.ofRows
private theorem box13218_13_gram18_left_eq : splitChild? row13218Orientation.signs box13218_13_gram16_right 0 0 1 8 (164640929912196) false = box13218_13_gram18_left := by decide +kernel

private def box13218_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram16_right 0 0 1 8 (164640929912196) true).map Grid.toRows)
private def box13218_13_gram18_right : Option (Grid 12) := box13218_13_gram18_rightRows.map Grid.ofRows
private theorem box13218_13_gram18_right_eq : splitChild? row13218Orientation.signs box13218_13_gram16_right 0 0 1 8 (164640929912196) true = box13218_13_gram18_right := by decide +kernel

private def box13218_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram18_left.bind (run row13218Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box13218_13_gram19_run0 : Option (Grid 12) := box13218_13_gram19_run0Rows.map Grid.ofRows
private theorem box13218_13_gram19_run0_eq : (box13218_13_gram18_left.bind (run row13218Orientation.signs 1 0x61a8)) = box13218_13_gram19_run0 := by decide +kernel

private theorem box13218_13_gram19_run : box13218_13_gram18_left.bind (run row13218Orientation.signs 1 0x61a8) = box13218_13_gram19_run0 :=
  box13218_13_gram19_run0_eq

private def box13218_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram19_run0 0 0 1 9 (164640929912196) false).map Grid.toRows)
private def box13218_13_gram19_left : Option (Grid 12) := box13218_13_gram19_leftRows.map Grid.ofRows
private theorem box13218_13_gram19_left_eq : splitChild? row13218Orientation.signs box13218_13_gram19_run0 0 0 1 9 (164640929912196) false = box13218_13_gram19_left := by decide +kernel

private def box13218_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram19_run0 0 0 1 9 (164640929912196) true).map Grid.toRows)
private def box13218_13_gram19_right : Option (Grid 12) := box13218_13_gram19_rightRows.map Grid.ofRows
private theorem box13218_13_gram19_right_eq : splitChild? row13218Orientation.signs box13218_13_gram19_run0 0 0 1 9 (164640929912196) true = box13218_13_gram19_right := by decide +kernel

private def box13218_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram19_left.bind (run row13218Orientation.signs 32 0x932121602130612032106198609893a691a681a690a6a096a98621766194a0847263603276a184a164a1a861a36190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a361706160312130321061a86498619891a681a621a68496a986a194603276a184a164a1a8612130321064a961a8619891a621a6a986a194a86161a8619891a6a986a194a86161a8619891a6a986a194a981a081a8616198a194a981))).map Grid.toRows)
private def box13218_13_gram20_run0 : Option (Grid 12) := box13218_13_gram20_run0Rows.map Grid.ofRows
private theorem box13218_13_gram20_run0_eq : (box13218_13_gram19_left.bind (run row13218Orientation.signs 32 0x932121602130612032106198609893a691a681a690a6a096a98621766194a0847263603276a184a164a1a861a36190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a361706160312130321061a86498619891a681a621a68496a986a194603276a184a164a1a8612130321064a961a8619891a621a6a986a194a86161a8619891a6a986a194a86161a8619891a6a986a194a981a081a8616198a194a981)) = box13218_13_gram20_run0 := by decide +kernel

private def box13218_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram20_run0.bind (run row13218Orientation.signs 32 0x932121602130612032106198609893a691a681a690a6a096a98621766194a0847263603276a184a164a1a861a36190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a361706160312130321061a86498619891a681a621a68496a986a194))).map Grid.toRows)
private def box13218_13_gram20_run32 : Option (Grid 12) := box13218_13_gram20_run32Rows.map Grid.ofRows
private theorem box13218_13_gram20_run32_eq : (box13218_13_gram20_run0.bind (run row13218Orientation.signs 32 0x932121602130612032106198609893a691a681a690a6a096a98621766194a0847263603276a184a164a1a861a36190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a361706160312130321061a86498619891a681a621a68496a986a194)) = box13218_13_gram20_run32 := by decide +kernel

private def box13218_13_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram20_run32.bind (run row13218Orientation.signs 25 0x932121602130612032106198609893a691a681a690a6a096a98621766194a0847263603276a184a164a1a861a36190318031))).map Grid.toRows)
private def box13218_13_gram20_run64 : Option (Grid 12) := box13218_13_gram20_run64Rows.map Grid.ofRows
private theorem box13218_13_gram20_run64_eq : (box13218_13_gram20_run32.bind (run row13218Orientation.signs 25 0x932121602130612032106198609893a691a681a690a6a096a98621766194a0847263603276a184a164a1a861a36190318031)) = box13218_13_gram20_run64 := by decide +kernel

private theorem box13218_13_gram20_run : box13218_13_gram19_left.bind (run row13218Orientation.signs 89 0x932121602130612032106198609893a691a681a690a6a096a98621766194a0847263603276a184a164a1a861a36190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a361706160312130321061a86498619891a681a621a68496a986a194603276a184a164a1a8612130321064a961a8619891a621a6a986a194a86161a8619891a6a986a194a86161a8619891a6a986a194a981a081a8616198a194a981) = box13218_13_gram20_run64 :=
  run_from_eq row13218Orientation.signs 32 57 0x932121602130612032106198609893a691a681a690a6a096a98621766194a0847263603276a184a164a1a861a36190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a361706160312130321061a86498619891a681a621a68496a986a194603276a184a164a1a8612130321064a961a8619891a621a6a986a194a86161a8619891a6a986a194a86161a8619891a6a986a194a981a081a8616198a194a981 box13218_13_gram20_run0_eq (run_from_eq row13218Orientation.signs 32 25 0x932121602130612032106198609893a691a681a690a6a096a98621766194a0847263603276a184a164a1a861a36190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a361706160312130321061a86498619891a681a621a68496a986a194 box13218_13_gram20_run32_eq (box13218_13_gram20_run64_eq))

def box13218_13_gram20 : Tree 12 := .close 89 0x932121602130612032106198609893a691a681a690a6a096a98621766194a0847263603276a184a164a1a861a36190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a361706160312130321061a86498619891a681a621a68496a986a194603276a184a164a1a8612130321064a961a8619891a621a6a986a194a86161a8619891a6a986a194a86161a8619891a6a986a194a981a081a8616198a194a981
private theorem box13218_13_gram20_checked : box13218_13_gram20.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box13218_13_gram20_run (by decide +kernel)

private theorem box13218_13_gram21_run : box13218_13_gram19_right.bind (run row13218Orientation.signs 0 0x0) = box13218_13_gram19_right :=
  run_from_zero row13218Orientation.signs 0 box13218_13_gram19_right

private def box13218_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram19_right 0 0 1 9 (186800457873884) false).map Grid.toRows)
private def box13218_13_gram21_left : Option (Grid 12) := box13218_13_gram21_leftRows.map Grid.ofRows
private theorem box13218_13_gram21_left_eq : splitChild? row13218Orientation.signs box13218_13_gram19_right 0 0 1 9 (186800457873884) false = box13218_13_gram21_left := by decide +kernel

private def box13218_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram19_right 0 0 1 9 (186800457873884) true).map Grid.toRows)
private def box13218_13_gram21_right : Option (Grid 12) := box13218_13_gram21_rightRows.map Grid.ofRows
private theorem box13218_13_gram21_right_eq : splitChild? row13218Orientation.signs box13218_13_gram19_right 0 0 1 9 (186800457873884) true = box13218_13_gram21_right := by decide +kernel

private def box13218_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram21_left.bind (run row13218Orientation.signs 5 0x60323260903160316198))).map Grid.toRows)
private def box13218_13_gram22_run0 : Option (Grid 12) := box13218_13_gram22_run0Rows.map Grid.ofRows
private theorem box13218_13_gram22_run0_eq : (box13218_13_gram21_left.bind (run row13218Orientation.signs 5 0x60323260903160316198)) = box13218_13_gram22_run0 := by decide +kernel

private theorem box13218_13_gram22_run : box13218_13_gram21_left.bind (run row13218Orientation.signs 5 0x60323260903160316198) = box13218_13_gram22_run0 :=
  box13218_13_gram22_run0_eq

private def box13218_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram22_run0 0 0 1 8 (142481401950508) false).map Grid.toRows)
private def box13218_13_gram22_left : Option (Grid 12) := box13218_13_gram22_leftRows.map Grid.ofRows
private theorem box13218_13_gram22_left_eq : splitChild? row13218Orientation.signs box13218_13_gram22_run0 0 0 1 8 (142481401950508) false = box13218_13_gram22_left := by decide +kernel

private def box13218_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram22_run0 0 0 1 8 (142481401950508) true).map Grid.toRows)
private def box13218_13_gram22_right : Option (Grid 12) := box13218_13_gram22_rightRows.map Grid.ofRows
private theorem box13218_13_gram22_right_eq : splitChild? row13218Orientation.signs box13218_13_gram22_run0 0 0 1 8 (142481401950508) true = box13218_13_gram22_right := by decide +kernel

private def box13218_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram22_left.bind (run row13218Orientation.signs 7 0x6130632061986098908690818031))).map Grid.toRows)
private def box13218_13_gram23_run0 : Option (Grid 12) := box13218_13_gram23_run0Rows.map Grid.ofRows
private theorem box13218_13_gram23_run0_eq : (box13218_13_gram22_left.bind (run row13218Orientation.signs 7 0x6130632061986098908690818031)) = box13218_13_gram23_run0 := by decide +kernel

private theorem box13218_13_gram23_run : box13218_13_gram22_left.bind (run row13218Orientation.signs 7 0x6130632061986098908690818031) = box13218_13_gram23_run0 :=
  box13218_13_gram23_run0_eq

def box13218_13_gram23 : Tree 12 := .close 7 0x6130632061986098908690818031
private theorem box13218_13_gram23_checked : box13218_13_gram23.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box13218_13_gram23_run (by decide +kernel)

private def box13218_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram22_right.bind (run row13218Orientation.signs 10 0x3160632060989086903161986098938190818031))).map Grid.toRows)
private def box13218_13_gram24_run0 : Option (Grid 12) := box13218_13_gram24_run0Rows.map Grid.ofRows
private theorem box13218_13_gram24_run0_eq : (box13218_13_gram22_right.bind (run row13218Orientation.signs 10 0x3160632060989086903161986098938190818031)) = box13218_13_gram24_run0 := by decide +kernel

private theorem box13218_13_gram24_run : box13218_13_gram22_right.bind (run row13218Orientation.signs 10 0x3160632060989086903161986098938190818031) = box13218_13_gram24_run0 :=
  box13218_13_gram24_run0_eq

def box13218_13_gram24 : Tree 12 := .close 10 0x3160632060989086903161986098938190818031
private theorem box13218_13_gram24_checked : box13218_13_gram24.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box13218_13_gram24_run (by decide +kernel)

def box13218_13_gram22 : Tree 12 := .split 5 0x60323260903160316198 1 8 (142481401950508) box13218_13_gram23 box13218_13_gram24
private theorem box13218_13_gram22_checked : box13218_13_gram22.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box13218_13_gram22_run box13218_13_gram22_left_eq box13218_13_gram22_right_eq box13218_13_gram23_checked box13218_13_gram24_checked

private def box13218_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram21_right.bind (run row13218Orientation.signs 6 0x603232609031603161989381))).map Grid.toRows)
private def box13218_13_gram25_run0 : Option (Grid 12) := box13218_13_gram25_run0Rows.map Grid.ofRows
private theorem box13218_13_gram25_run0_eq : (box13218_13_gram21_right.bind (run row13218Orientation.signs 6 0x603232609031603161989381)) = box13218_13_gram25_run0 := by decide +kernel

private theorem box13218_13_gram25_run : box13218_13_gram21_right.bind (run row13218Orientation.signs 6 0x603232609031603161989381) = box13218_13_gram25_run0 :=
  box13218_13_gram25_run0_eq

private def box13218_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram25_run0 0 0 1 8 (142481401950508) false).map Grid.toRows)
private def box13218_13_gram25_left : Option (Grid 12) := box13218_13_gram25_leftRows.map Grid.ofRows
private theorem box13218_13_gram25_left_eq : splitChild? row13218Orientation.signs box13218_13_gram25_run0 0 0 1 8 (142481401950508) false = box13218_13_gram25_left := by decide +kernel

private def box13218_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram25_run0 0 0 1 8 (142481401950508) true).map Grid.toRows)
private def box13218_13_gram25_right : Option (Grid 12) := box13218_13_gram25_rightRows.map Grid.ofRows
private theorem box13218_13_gram25_right_eq : splitChild? row13218Orientation.signs box13218_13_gram25_run0 0 0 1 8 (142481401950508) true = box13218_13_gram25_right := by decide +kernel

private def box13218_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram25_left.bind (run row13218Orientation.signs 17 0x60212160613021306320321060989086216360323260632061986098908690818031))).map Grid.toRows)
private def box13218_13_gram26_run0 : Option (Grid 12) := box13218_13_gram26_run0Rows.map Grid.ofRows
private theorem box13218_13_gram26_run0_eq : (box13218_13_gram25_left.bind (run row13218Orientation.signs 17 0x60212160613021306320321060989086216360323260632061986098908690818031)) = box13218_13_gram26_run0 := by decide +kernel

private theorem box13218_13_gram26_run : box13218_13_gram25_left.bind (run row13218Orientation.signs 17 0x60212160613021306320321060989086216360323260632061986098908690818031) = box13218_13_gram26_run0 :=
  box13218_13_gram26_run0_eq

def box13218_13_gram26 : Tree 12 := .close 17 0x60212160613021306320321060989086216360323260632061986098908690818031
private theorem box13218_13_gram26_checked : box13218_13_gram26.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box13218_13_gram26_run (by decide +kernel)

private def box13218_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram25_right.bind (run row13218Orientation.signs 21 0x216021306120603232612130321021633260213063206098908660323260632061986098908690818031))).map Grid.toRows)
private def box13218_13_gram27_run0 : Option (Grid 12) := box13218_13_gram27_run0Rows.map Grid.ofRows
private theorem box13218_13_gram27_run0_eq : (box13218_13_gram25_right.bind (run row13218Orientation.signs 21 0x216021306120603232612130321021633260213063206098908660323260632061986098908690818031)) = box13218_13_gram27_run0 := by decide +kernel

private theorem box13218_13_gram27_run : box13218_13_gram25_right.bind (run row13218Orientation.signs 21 0x216021306120603232612130321021633260213063206098908660323260632061986098908690818031) = box13218_13_gram27_run0 :=
  box13218_13_gram27_run0_eq

def box13218_13_gram27 : Tree 12 := .close 21 0x216021306120603232612130321021633260213063206098908660323260632061986098908690818031
private theorem box13218_13_gram27_checked : box13218_13_gram27.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box13218_13_gram27_run (by decide +kernel)

def box13218_13_gram25 : Tree 12 := .split 6 0x603232609031603161989381 1 8 (142481401950508) box13218_13_gram26 box13218_13_gram27
private theorem box13218_13_gram25_checked : box13218_13_gram25.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box13218_13_gram25_run box13218_13_gram25_left_eq box13218_13_gram25_right_eq box13218_13_gram26_checked box13218_13_gram27_checked

def box13218_13_gram21 : Tree 12 := .split 0 0x0 1 9 (186800457873884) box13218_13_gram22 box13218_13_gram25
private theorem box13218_13_gram21_checked : box13218_13_gram21.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box13218_13_gram21_run box13218_13_gram21_left_eq box13218_13_gram21_right_eq box13218_13_gram22_checked box13218_13_gram25_checked

def box13218_13_gram19 : Tree 12 := .split 1 0x61a8 1 9 (164640929912196) box13218_13_gram20 box13218_13_gram21
private theorem box13218_13_gram19_checked : box13218_13_gram19.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box13218_13_gram19_run box13218_13_gram19_left_eq box13218_13_gram19_right_eq box13218_13_gram20_checked box13218_13_gram21_checked

private def box13218_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram18_right.bind (run row13218Orientation.signs 32 0x64a861a86498a89684964296a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a8649884966498849664988431))).map Grid.toRows)
private def box13218_13_gram28_run0 : Option (Grid 12) := box13218_13_gram28_run0Rows.map Grid.ofRows
private theorem box13218_13_gram28_run0_eq : (box13218_13_gram18_right.bind (run row13218Orientation.signs 32 0x64a861a86498a89684964296a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a8649884966498849664988431)) = box13218_13_gram28_run0 := by decide +kernel

private def box13218_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram28_run0.bind (run row13218Orientation.signs 8 0x64a861a86498a89684964296a96464a8))).map Grid.toRows)
private def box13218_13_gram28_run32 : Option (Grid 12) := box13218_13_gram28_run32Rows.map Grid.ofRows
private theorem box13218_13_gram28_run32_eq : (box13218_13_gram28_run0.bind (run row13218Orientation.signs 8 0x64a861a86498a89684964296a96464a8)) = box13218_13_gram28_run32 := by decide +kernel

private theorem box13218_13_gram28_run : box13218_13_gram18_right.bind (run row13218Orientation.signs 40 0x64a861a86498a89684964296a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a8649884966498849664988431) = box13218_13_gram28_run32 :=
  run_from_eq row13218Orientation.signs 32 8 0x64a861a86498a89684964296a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a8649884966498849664988431 box13218_13_gram28_run0_eq (box13218_13_gram28_run32_eq)

private def box13218_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram28_run32 0 0 1 9 (174398557222464) false).map Grid.toRows)
private def box13218_13_gram28_left : Option (Grid 12) := box13218_13_gram28_leftRows.map Grid.ofRows
private theorem box13218_13_gram28_left_eq : splitChild? row13218Orientation.signs box13218_13_gram28_run32 0 0 1 9 (174398557222464) false = box13218_13_gram28_left := by decide +kernel

private def box13218_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram28_run32 0 0 1 9 (174398557222464) true).map Grid.toRows)
private def box13218_13_gram28_right : Option (Grid 12) := box13218_13_gram28_rightRows.map Grid.ofRows
private theorem box13218_13_gram28_right_eq : splitChild? row13218Orientation.signs box13218_13_gram28_run32 0 0 1 9 (174398557222464) true = box13218_13_gram28_right := by decide +kernel

private def box13218_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram28_left.bind (run row13218Orientation.signs 3 0xa196a1866194))).map Grid.toRows)
private def box13218_13_gram29_run0 : Option (Grid 12) := box13218_13_gram29_run0Rows.map Grid.ofRows
private theorem box13218_13_gram29_run0_eq : (box13218_13_gram28_left.bind (run row13218Orientation.signs 3 0xa196a1866194)) = box13218_13_gram29_run0 := by decide +kernel

private theorem box13218_13_gram29_run : box13218_13_gram28_left.bind (run row13218Orientation.signs 3 0xa196a1866194) = box13218_13_gram29_run0 :=
  box13218_13_gram29_run0_eq

def box13218_13_gram29 : Tree 12 := .close 3 0xa196a1866194
private theorem box13218_13_gram29_checked : box13218_13_gram29.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box13218_13_gram29_run (by decide +kernel)

private def box13218_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram28_right.bind (run row13218Orientation.signs 32 0x64a861a86498a89684966194a184a9648143436164a861a86498a8968496a96464a86498a8968496a184a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a89684966194a96464a86498a8968496a96464a86498a8968496a964763164a86498a89684966194a96464a86498a8968496a96464a86498a8968496a9649341))).map Grid.toRows)
private def box13218_13_gram30_run0 : Option (Grid 12) := box13218_13_gram30_run0Rows.map Grid.ofRows
private theorem box13218_13_gram30_run0_eq : (box13218_13_gram28_right.bind (run row13218Orientation.signs 32 0x64a861a86498a89684966194a184a9648143436164a861a86498a8968496a96464a86498a8968496a184a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a89684966194a96464a86498a8968496a96464a86498a8968496a964763164a86498a89684966194a96464a86498a8968496a96464a86498a8968496a9649341)) = box13218_13_gram30_run0 := by decide +kernel

private def box13218_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram30_run0.bind (run row13218Orientation.signs 32 0x64a861a86498a89684966194a184a9648143436164a861a86498a8968496a96464a86498a8968496a184a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498))).map Grid.toRows)
private def box13218_13_gram30_run32 : Option (Grid 12) := box13218_13_gram30_run32Rows.map Grid.ofRows
private theorem box13218_13_gram30_run32_eq : (box13218_13_gram30_run0.bind (run row13218Orientation.signs 32 0x64a861a86498a89684966194a184a9648143436164a861a86498a8968496a96464a86498a8968496a184a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498)) = box13218_13_gram30_run32 := by decide +kernel

private def box13218_13_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram30_run32.bind (run row13218Orientation.signs 7 0x64a861a86498a89684966194a184))).map Grid.toRows)
private def box13218_13_gram30_run64 : Option (Grid 12) := box13218_13_gram30_run64Rows.map Grid.ofRows
private theorem box13218_13_gram30_run64_eq : (box13218_13_gram30_run32.bind (run row13218Orientation.signs 7 0x64a861a86498a89684966194a184)) = box13218_13_gram30_run64 := by decide +kernel

private theorem box13218_13_gram30_run : box13218_13_gram28_right.bind (run row13218Orientation.signs 71 0x64a861a86498a89684966194a184a9648143436164a861a86498a8968496a96464a86498a8968496a184a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a89684966194a96464a86498a8968496a96464a86498a8968496a964763164a86498a89684966194a96464a86498a8968496a96464a86498a8968496a9649341) = box13218_13_gram30_run64 :=
  run_from_eq row13218Orientation.signs 32 39 0x64a861a86498a89684966194a184a9648143436164a861a86498a8968496a96464a86498a8968496a184a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a89684966194a96464a86498a8968496a96464a86498a8968496a964763164a86498a89684966194a96464a86498a8968496a96464a86498a8968496a9649341 box13218_13_gram30_run0_eq (run_from_eq row13218Orientation.signs 32 7 0x64a861a86498a89684966194a184a9648143436164a861a86498a8968496a96464a86498a8968496a184a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498 box13218_13_gram30_run32_eq (box13218_13_gram30_run64_eq))

private def box13218_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram30_run64 0 0 1 9 (191679271529018) false).map Grid.toRows)
private def box13218_13_gram30_left : Option (Grid 12) := box13218_13_gram30_leftRows.map Grid.ofRows
private theorem box13218_13_gram30_left_eq : splitChild? row13218Orientation.signs box13218_13_gram30_run64 0 0 1 9 (191679271529018) false = box13218_13_gram30_left := by decide +kernel

private def box13218_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram30_run64 0 0 1 9 (191679271529018) true).map Grid.toRows)
private def box13218_13_gram30_right : Option (Grid 12) := box13218_13_gram30_rightRows.map Grid.ofRows
private theorem box13218_13_gram30_right_eq : splitChild? row13218Orientation.signs box13218_13_gram30_run64 0 0 1 9 (191679271529018) true = box13218_13_gram30_right := by decide +kernel

private def box13218_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram30_left.bind (run row13218Orientation.signs 18 0x9164649364a193814361934161a891a681a6a896a18663946194a184a964649393814361))).map Grid.toRows)
private def box13218_13_gram31_run0 : Option (Grid 12) := box13218_13_gram31_run0Rows.map Grid.ofRows
private theorem box13218_13_gram31_run0_eq : (box13218_13_gram30_left.bind (run row13218Orientation.signs 18 0x9164649364a193814361934161a891a681a6a896a18663946194a184a964649393814361)) = box13218_13_gram31_run0 := by decide +kernel

private theorem box13218_13_gram31_run : box13218_13_gram30_left.bind (run row13218Orientation.signs 18 0x9164649364a193814361934161a891a681a6a896a18663946194a184a964649393814361) = box13218_13_gram31_run0 :=
  box13218_13_gram31_run0_eq

def box13218_13_gram31 : Tree 12 := .close 18 0x9164649364a193814361934161a891a681a6a896a18663946194a184a964649393814361
private theorem box13218_13_gram31_checked : box13218_13_gram31.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box13218_13_gram31_run (by decide +kernel)

private def box13218_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram30_right.bind (run row13218Orientation.signs 32 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130321064a861a864986398a896849697a46194a184a964936421638143938143612130321064a861a864986398a8968496a3966194a184a964936421638143938143613260213064a861a864986398a89684966194a184a964936481436032938143616031326064a861a864986398a89684966194a184a964936481436032938143616031326064a861a864986398a89684966194a184a96481436032938143616031326064a861a864986398a89684966194a184a96481439381436193416031))).map Grid.toRows)
private def box13218_13_gram32_run0 : Option (Grid 12) := box13218_13_gram32_run0Rows.map Grid.ofRows
private theorem box13218_13_gram32_run0_eq : (box13218_13_gram30_right.bind (run row13218Orientation.signs 32 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130321064a861a864986398a896849697a46194a184a964936421638143938143612130321064a861a864986398a8968496a3966194a184a964936421638143938143613260213064a861a864986398a89684966194a184a964936481436032938143616031326064a861a864986398a89684966194a184a964936481436032938143616031326064a861a864986398a89684966194a184a96481436032938143616031326064a861a864986398a89684966194a184a96481439381436193416031)) = box13218_13_gram32_run0 := by decide +kernel

private def box13218_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram32_run0.bind (run row13218Orientation.signs 32 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130321064a861a864986398a896849697a46194a184a964936421638143938143612130321064a861a864986398a8968496a3966194a184a964936421638143938143613260213064a861a864986398a89684966194a184a964936481436032938143616031326064a861a864986398a89684966194a184a9649364814360329381))).map Grid.toRows)
private def box13218_13_gram32_run32 : Option (Grid 12) := box13218_13_gram32_run32Rows.map Grid.ofRows
private theorem box13218_13_gram32_run32_eq : (box13218_13_gram32_run0.bind (run row13218Orientation.signs 32 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130321064a861a864986398a896849697a46194a184a964936421638143938143612130321064a861a864986398a8968496a3966194a184a964936421638143938143613260213064a861a864986398a89684966194a184a964936481436032938143616031326064a861a864986398a89684966194a184a9649364814360329381)) = box13218_13_gram32_run32 := by decide +kernel

private def box13218_13_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram32_run32.bind (run row13218Orientation.signs 32 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130321064a861a864986398a896849697a46194a184a964936421638143938143612130321064a861a864986398a8968496a3966194a184a9649364216381439381))).map Grid.toRows)
private def box13218_13_gram32_run64 : Option (Grid 12) := box13218_13_gram32_run64Rows.map Grid.ofRows
private theorem box13218_13_gram32_run64_eq : (box13218_13_gram32_run32.bind (run row13218Orientation.signs 32 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130321064a861a864986398a896849697a46194a184a964936421638143938143612130321064a861a864986398a8968496a3966194a184a9649364216381439381)) = box13218_13_gram32_run64 := by decide +kernel

private def box13218_13_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram32_run64.bind (run row13218Orientation.signs 32 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130))).map Grid.toRows)
private def box13218_13_gram32_run96 : Option (Grid 12) := box13218_13_gram32_run96Rows.map Grid.ofRows
private theorem box13218_13_gram32_run96_eq : (box13218_13_gram32_run64.bind (run row13218Orientation.signs 32 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130)) = box13218_13_gram32_run96 := by decide +kernel

private def box13218_13_gram32_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram32_run96.bind (run row13218Orientation.signs 16 0x72b99286b29597a474839763746392637263824387a176a164a142a193814361))).map Grid.toRows)
private def box13218_13_gram32_run128 : Option (Grid 12) := box13218_13_gram32_run128Rows.map Grid.ofRows
private theorem box13218_13_gram32_run128_eq : (box13218_13_gram32_run96.bind (run row13218Orientation.signs 16 0x72b99286b29597a474839763746392637263824387a176a164a142a193814361)) = box13218_13_gram32_run128 := by decide +kernel

private theorem box13218_13_gram32_run : box13218_13_gram30_right.bind (run row13218Orientation.signs 144 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130321064a861a864986398a896849697a46194a184a964936421638143938143612130321064a861a864986398a8968496a3966194a184a964936421638143938143613260213064a861a864986398a89684966194a184a964936481436032938143616031326064a861a864986398a89684966194a184a964936481436032938143616031326064a861a864986398a89684966194a184a96481436032938143616031326064a861a864986398a89684966194a184a96481439381436193416031) = box13218_13_gram32_run128 :=
  run_from_eq row13218Orientation.signs 32 112 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130321064a861a864986398a896849697a46194a184a964936421638143938143612130321064a861a864986398a8968496a3966194a184a964936421638143938143613260213064a861a864986398a89684966194a184a964936481436032938143616031326064a861a864986398a89684966194a184a964936481436032938143616031326064a861a864986398a89684966194a184a96481436032938143616031326064a861a864986398a89684966194a184a96481439381436193416031 box13218_13_gram32_run0_eq (run_from_eq row13218Orientation.signs 32 80 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130321064a861a864986398a896849697a46194a184a964936421638143938143612130321064a861a864986398a8968496a3966194a184a964936421638143938143613260213064a861a864986398a89684966194a184a964936481436032938143616031326064a861a864986398a89684966194a184a9649364814360329381 box13218_13_gram32_run32_eq (run_from_eq row13218Orientation.signs 32 48 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130321064a861a864986398a896849697a46194a184a964936421638143938143612130321064a861a864986398a8968496a3966194a184a9649364216381439381 box13218_13_gram32_run64_eq (run_from_eq row13218Orientation.signs 32 16 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130 box13218_13_gram32_run96_eq (box13218_13_gram32_run128_eq))))

def box13218_13_gram32 : Tree 12 := .close 144 0x72b99286b29597a474839763746392637263824387a176a164a142a1938143618231632121303210649884966194a18493644263216381439732613243612130321064a864986398a89684966194a9649364a2637263216376a1938143612130321064a861a864986398a896849697a46194a184a964936421638143938143612130321064a861a864986398a8968496a3966194a184a964936421638143938143613260213064a861a864986398a89684966194a184a964936481436032938143616031326064a861a864986398a89684966194a184a964936481436032938143616031326064a861a864986398a89684966194a184a96481436032938143616031326064a861a864986398a89684966194a184a96481439381436193416031
private theorem box13218_13_gram32_checked : box13218_13_gram32.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box13218_13_gram32_run (by decide +kernel)

def box13218_13_gram30 : Tree 12 := .split 71 0x64a861a86498a89684966194a184a9648143436164a861a86498a8968496a96464a86498a8968496a184a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a89684966194a96464a86498a8968496a96464a86498a8968496a964763164a86498a89684966194a96464a86498a8968496a96464a86498a8968496a9649341 1 9 (191679271529018) box13218_13_gram31 box13218_13_gram32
private theorem box13218_13_gram30_checked : box13218_13_gram30.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box13218_13_gram30_run box13218_13_gram30_left_eq box13218_13_gram30_right_eq box13218_13_gram31_checked box13218_13_gram32_checked

def box13218_13_gram28 : Tree 12 := .split 40 0x64a861a86498a89684964296a96464a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a8649884966498849664988431 1 9 (174398557222464) box13218_13_gram29 box13218_13_gram30
private theorem box13218_13_gram28_checked : box13218_13_gram28.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box13218_13_gram28_run box13218_13_gram28_left_eq box13218_13_gram28_right_eq box13218_13_gram29_checked box13218_13_gram30_checked

def box13218_13_gram18 : Tree 12 := .split 0 0x0 1 8 (164640929912196) box13218_13_gram19 box13218_13_gram28
private theorem box13218_13_gram18_checked : box13218_13_gram18.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box13218_13_gram18_run box13218_13_gram18_left_eq box13218_13_gram18_right_eq box13218_13_gram19_checked box13218_13_gram28_checked

def box13218_13_gram16 : Tree 12 := .split 0 0x0 1 9 (120321873988820) box13218_13_gram17 box13218_13_gram18
theorem box13218_13_gram16_checked : box13218_13_gram16.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_13_gram16_run box13218_13_gram16_left_eq box13218_13_gram16_right_eq box13218_13_gram17_checked box13218_13_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

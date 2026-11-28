module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10530 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10530_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10530Pattern row10530Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box10530_0_start : Option (Grid 12) := box10530_0_startRows.map Grid.ofRows
private theorem box10530_0_start_eq : (some (angleStart row10530Pattern row10530Cuts (203787883138514, 205265626766245))) = box10530_0_start := by decide +kernel

private def box10530_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_0_start.bind (run row10530Orientation.signs 1 0x6032))).map Grid.toRows)
private def box10530_0_gram0_run0 : Option (Grid 12) := box10530_0_gram0_run0Rows.map Grid.ofRows
private theorem box10530_0_gram0_run0_eq : (box10530_0_start.bind (run row10530Orientation.signs 1 0x6032)) = box10530_0_gram0_run0 := by decide +kernel

private theorem box10530_0_gram0_run : box10530_0_start.bind (run row10530Orientation.signs 1 0x6032) = box10530_0_gram0_run0 :=
  box10530_0_gram0_run0_eq

private def box10530_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_0_gram0_run0 0 0 3 9 (-109437752420078) false).map Grid.toRows)
private def box10530_0_gram0_left : Option (Grid 12) := box10530_0_gram0_leftRows.map Grid.ofRows
private theorem box10530_0_gram0_left_eq : splitChild? row10530Orientation.signs box10530_0_gram0_run0 0 0 3 9 (-109437752420078) false = box10530_0_gram0_left := by decide +kernel

private def box10530_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_0_gram0_run0 0 0 3 9 (-109437752420078) true).map Grid.toRows)
private def box10530_0_gram0_right : Option (Grid 12) := box10530_0_gram0_rightRows.map Grid.ofRows
private theorem box10530_0_gram0_right_eq : splitChild? row10530Orientation.signs box10530_0_gram0_run0 0 0 3 9 (-109437752420078) true = box10530_0_gram0_right := by decide +kernel

private def box10530_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_0_gram0_left.bind (run row10530Orientation.signs 32 0x6032603140314380326063976184649393616031403143806130814360326031403143803260613060a861846493a08381436032a041403143803260a198a396439698634031438063979263814343914031))).map Grid.toRows)
private def box10530_0_gram1_run0 : Option (Grid 12) := box10530_0_gram1_run0Rows.map Grid.ofRows
private theorem box10530_0_gram1_run0_eq : (box10530_0_gram0_left.bind (run row10530Orientation.signs 32 0x6032603140314380326063976184649393616031403143806130814360326031403143803260613060a861846493a08381436032a041403143803260a198a396439698634031438063979263814343914031)) = box10530_0_gram1_run0 := by decide +kernel

private def box10530_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_0_gram1_run0.bind (run row10530Orientation.signs 9 0x603260314031438032606397618464939361))).map Grid.toRows)
private def box10530_0_gram1_run32 : Option (Grid 12) := box10530_0_gram1_run32Rows.map Grid.ofRows
private theorem box10530_0_gram1_run32_eq : (box10530_0_gram1_run0.bind (run row10530Orientation.signs 9 0x603260314031438032606397618464939361)) = box10530_0_gram1_run32 := by decide +kernel

private theorem box10530_0_gram1_run : box10530_0_gram0_left.bind (run row10530Orientation.signs 41 0x6032603140314380326063976184649393616031403143806130814360326031403143803260613060a861846493a08381436032a041403143803260a198a396439698634031438063979263814343914031) = box10530_0_gram1_run32 :=
  run_from_eq row10530Orientation.signs 32 9 0x6032603140314380326063976184649393616031403143806130814360326031403143803260613060a861846493a08381436032a041403143803260a198a396439698634031438063979263814343914031 box10530_0_gram1_run0_eq (box10530_0_gram1_run32_eq)

private def box10530_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_0_gram1_run32 0 0 3 4 (82056972515691) false).map Grid.toRows)
private def box10530_0_gram1_left : Option (Grid 12) := box10530_0_gram1_leftRows.map Grid.ofRows
private theorem box10530_0_gram1_left_eq : splitChild? row10530Orientation.signs box10530_0_gram1_run32 0 0 3 4 (82056972515691) false = box10530_0_gram1_left := by decide +kernel

private def box10530_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_0_gram1_run32 0 0 3 4 (82056972515691) true).map Grid.toRows)
private def box10530_0_gram1_right : Option (Grid 12) := box10530_0_gram1_rightRows.map Grid.ofRows
private theorem box10530_0_gram1_right_eq : splitChild? row10530Orientation.signs box10530_0_gram1_run32 0 0 3 4 (82056972515691) true = box10530_0_gram1_right := by decide +kernel

private def box10530_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_0_gram1_left.bind (run row10530Orientation.signs 14 0x40866084648380736073407387637063764370436031403143806130))).map Grid.toRows)
private def box10530_0_gram2_run0 : Option (Grid 12) := box10530_0_gram2_run0Rows.map Grid.ofRows
private theorem box10530_0_gram2_run0_eq : (box10530_0_gram1_left.bind (run row10530Orientation.signs 14 0x40866084648380736073407387637063764370436031403143806130)) = box10530_0_gram2_run0 := by decide +kernel

private theorem box10530_0_gram2_run : box10530_0_gram1_left.bind (run row10530Orientation.signs 14 0x40866084648380736073407387637063764370436031403143806130) = box10530_0_gram2_run0 :=
  box10530_0_gram2_run0_eq

def box10530_0_gram2 : Tree 12 := .close 14 0x40866084648380736073407387637063764370436031403143806130
private theorem box10530_0_gram2_checked : box10530_0_gram2.checkToFrom row10530Orientation.signs (fun _ => false) box10530_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box10530_0_gram2_run (by decide +kernel)

private def box10530_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_0_gram1_right.bind (run row10530Orientation.signs 32 0x2061603163212160613021303210217672b4b2746174607474637263426371637643704360327691423140313260613021304310429661846084649340313260))).map Grid.toRows)
private def box10530_0_gram3_run0 : Option (Grid 12) := box10530_0_gram3_run0Rows.map Grid.ofRows
private theorem box10530_0_gram3_run0_eq : (box10530_0_gram1_right.bind (run row10530Orientation.signs 32 0x2061603163212160613021303210217672b4b2746174607474637263426371637643704360327691423140313260613021304310429661846084649340313260)) = box10530_0_gram3_run0 := by decide +kernel

private theorem box10530_0_gram3_run : box10530_0_gram1_right.bind (run row10530Orientation.signs 32 0x2061603163212160613021303210217672b4b2746174607474637263426371637643704360327691423140313260613021304310429661846084649340313260) = box10530_0_gram3_run0 :=
  box10530_0_gram3_run0_eq

def box10530_0_gram3 : Tree 12 := .close 32 0x2061603163212160613021303210217672b4b2746174607474637263426371637643704360327691423140313260613021304310429661846084649340313260
private theorem box10530_0_gram3_checked : box10530_0_gram3.checkToFrom row10530Orientation.signs (fun _ => false) box10530_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box10530_0_gram3_run (by decide +kernel)

def box10530_0_gram1 : Tree 12 := .split 41 0x6032603140314380326063976184649393616031403143806130814360326031403143803260613060a861846493a08381436032a041403143803260a198a396439698634031438063979263814343914031 3 4 (82056972515691) box10530_0_gram2 box10530_0_gram3
private theorem box10530_0_gram1_checked : box10530_0_gram1.checkToFrom row10530Orientation.signs (fun _ => false) box10530_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box10530_0_gram1_run box10530_0_gram1_left_eq box10530_0_gram1_right_eq box10530_0_gram2_checked box10530_0_gram3_checked

private def box10530_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_0_gram0_right.bind (run row10530Orientation.signs 6 0x403143804031438076934031))).map Grid.toRows)
private def box10530_0_gram4_run0 : Option (Grid 12) := box10530_0_gram4_run0Rows.map Grid.ofRows
private theorem box10530_0_gram4_run0_eq : (box10530_0_gram0_right.bind (run row10530Orientation.signs 6 0x403143804031438076934031)) = box10530_0_gram4_run0 := by decide +kernel

private theorem box10530_0_gram4_run : box10530_0_gram0_right.bind (run row10530Orientation.signs 6 0x403143804031438076934031) = box10530_0_gram4_run0 :=
  box10530_0_gram4_run0_eq

private def box10530_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_0_gram4_run0 0 0 3 4 (96851582106740) false).map Grid.toRows)
private def box10530_0_gram4_left : Option (Grid 12) := box10530_0_gram4_leftRows.map Grid.ofRows
private theorem box10530_0_gram4_left_eq : splitChild? row10530Orientation.signs box10530_0_gram4_run0 0 0 3 4 (96851582106740) false = box10530_0_gram4_left := by decide +kernel

private def box10530_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_0_gram4_run0 0 0 3 4 (96851582106740) true).map Grid.toRows)
private def box10530_0_gram4_right : Option (Grid 12) := box10530_0_gram4_rightRows.map Grid.ofRows
private theorem box10530_0_gram4_right_eq : splitChild? row10530Orientation.signs box10530_0_gram4_run0 0 0 3 4 (96851582106740) true = box10530_0_gram4_right := by decide +kernel

private def box10530_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_0_gram4_left.bind (run row10530Orientation.signs 27 0x63b8b3766374b67364737463b643764376916470617076b8b3766184608487b364b3b673b643764381437043403143b8b384b3746483))).map Grid.toRows)
private def box10530_0_gram5_run0 : Option (Grid 12) := box10530_0_gram5_run0Rows.map Grid.ofRows
private theorem box10530_0_gram5_run0_eq : (box10530_0_gram4_left.bind (run row10530Orientation.signs 27 0x63b8b3766374b67364737463b643764376916470617076b8b3766184608487b364b3b673b643764381437043403143b8b384b3746483)) = box10530_0_gram5_run0 := by decide +kernel

private theorem box10530_0_gram5_run : box10530_0_gram4_left.bind (run row10530Orientation.signs 27 0x63b8b3766374b67364737463b643764376916470617076b8b3766184608487b364b3b673b643764381437043403143b8b384b3746483) = box10530_0_gram5_run0 :=
  box10530_0_gram5_run0_eq

def box10530_0_gram5 : Tree 12 := .close 27 0x63b8b3766374b67364737463b643764376916470617076b8b3766184608487b364b3b673b643764381437043403143b8b384b3746483
private theorem box10530_0_gram5_checked : box10530_0_gram5.checkToFrom row10530Orientation.signs (fun _ => false) box10530_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box10530_0_gram5_run (by decide +kernel)

private def box10530_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_0_gram4_right.bind (run row10530Orientation.signs 32 0x4310407676437043769164806470617043106184607481437143804370437691403161304310618481436043603240313260431060a86493a041304140314310))).map Grid.toRows)
private def box10530_0_gram6_run0 : Option (Grid 12) := box10530_0_gram6_run0Rows.map Grid.ofRows
private theorem box10530_0_gram6_run0_eq : (box10530_0_gram4_right.bind (run row10530Orientation.signs 32 0x4310407676437043769164806470617043106184607481437143804370437691403161304310618481436043603240313260431060a86493a041304140314310)) = box10530_0_gram6_run0 := by decide +kernel

private theorem box10530_0_gram6_run : box10530_0_gram4_right.bind (run row10530Orientation.signs 32 0x4310407676437043769164806470617043106184607481437143804370437691403161304310618481436043603240313260431060a86493a041304140314310) = box10530_0_gram6_run0 :=
  box10530_0_gram6_run0_eq

def box10530_0_gram6 : Tree 12 := .close 32 0x4310407676437043769164806470617043106184607481437143804370437691403161304310618481436043603240313260431060a86493a041304140314310
private theorem box10530_0_gram6_checked : box10530_0_gram6.checkToFrom row10530Orientation.signs (fun _ => false) box10530_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box10530_0_gram6_run (by decide +kernel)

def box10530_0_gram4 : Tree 12 := .split 6 0x403143804031438076934031 3 4 (96851582106740) box10530_0_gram5 box10530_0_gram6
private theorem box10530_0_gram4_checked : box10530_0_gram4.checkToFrom row10530Orientation.signs (fun _ => false) box10530_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box10530_0_gram4_run box10530_0_gram4_left_eq box10530_0_gram4_right_eq box10530_0_gram5_checked box10530_0_gram6_checked

def box10530_0_gram0 : Tree 12 := .split 1 0x6032 3 9 (-109437752420078) box10530_0_gram1 box10530_0_gram4
private theorem box10530_0_gram0_checked : box10530_0_gram0.checkToFrom row10530Orientation.signs (fun _ => false) box10530_0_start = true :=
  Tree.checkToFrom_split_eq box10530_0_gram0_run box10530_0_gram0_left_eq box10530_0_gram0_right_eq box10530_0_gram1_checked box10530_0_gram4_checked

def box10530_0 : CoherenceTree 12 := .box box10530_0_gram0

theorem box10530_0_checked : box10530_0.withAngles row10530Pattern row10530Orientation.signs row10530Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10530Pattern) (s := row10530Orientation.signs) (cuts := row10530Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box10530_0_gram0)
    box10530_0_start_eq box10530_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

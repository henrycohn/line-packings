module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.Bounds

/-! # Gram checks for row 23068 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_15_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram146_right.bind (run row23068Orientation.signs 7 0x85b1b185718385b181b5b185ba81))).map Grid.toRows)
private def box23068_15_gram226_run0 : Option (Grid 12) := box23068_15_gram226_run0Rows.map Grid.ofRows
private theorem box23068_15_gram226_run0_eq : (box23068_15_gram146_right.bind (run row23068Orientation.signs 7 0x85b1b185718385b181b5b185ba81)) = box23068_15_gram226_run0 := by decide +kernel

private theorem box23068_15_gram226_run : box23068_15_gram146_right.bind (run row23068Orientation.signs 7 0x85b1b185718385b181b5b185ba81) = box23068_15_gram226_run0 :=
  box23068_15_gram226_run0_eq

private def box23068_15_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram226_run0 0 0 0 5 (189755200933362) false).map Grid.toRows)
private def box23068_15_gram226_left : Option (Grid 12) := box23068_15_gram226_leftRows.map Grid.ofRows
private theorem box23068_15_gram226_left_eq : splitChild? row23068Orientation.signs box23068_15_gram226_run0 0 0 0 5 (189755200933362) false = box23068_15_gram226_left := by decide +kernel

private def box23068_15_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram226_run0 0 0 0 5 (189755200933362) true).map Grid.toRows)
private def box23068_15_gram226_right : Option (Grid 12) := box23068_15_gram226_rightRows.map Grid.ofRows
private theorem box23068_15_gram226_right_eq : splitChild? row23068Orientation.signs box23068_15_gram226_run0 0 0 0 5 (189755200933362) true = box23068_15_gram226_right := by decide +kernel

private def box23068_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram226_left.bind (run row23068Orientation.signs 3 0xb18585315310))).map Grid.toRows)
private def box23068_15_gram227_run0 : Option (Grid 12) := box23068_15_gram227_run0Rows.map Grid.ofRows
private theorem box23068_15_gram227_run0_eq : (box23068_15_gram226_left.bind (run row23068Orientation.signs 3 0xb18585315310)) = box23068_15_gram227_run0 := by decide +kernel

private theorem box23068_15_gram227_run : box23068_15_gram226_left.bind (run row23068Orientation.signs 3 0xb18585315310) = box23068_15_gram227_run0 :=
  box23068_15_gram227_run0_eq

def box23068_15_gram227 : Tree 12 := .close 3 0xb18585315310
private theorem box23068_15_gram227_checked : box23068_15_gram227.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram226_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram227_run (by decide +kernel)

private def box23068_15_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram226_right.bind (run row23068Orientation.signs 3 0xa3b8b3515310))).map Grid.toRows)
private def box23068_15_gram228_run0 : Option (Grid 12) := box23068_15_gram228_run0Rows.map Grid.ofRows
private theorem box23068_15_gram228_run0_eq : (box23068_15_gram226_right.bind (run row23068Orientation.signs 3 0xa3b8b3515310)) = box23068_15_gram228_run0 := by decide +kernel

private theorem box23068_15_gram228_run : box23068_15_gram226_right.bind (run row23068Orientation.signs 3 0xa3b8b3515310) = box23068_15_gram228_run0 :=
  box23068_15_gram228_run0_eq

private def box23068_15_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram228_run0 0 0 0 5 (199727029291400) false).map Grid.toRows)
private def box23068_15_gram228_left : Option (Grid 12) := box23068_15_gram228_leftRows.map Grid.ofRows
private theorem box23068_15_gram228_left_eq : splitChild? row23068Orientation.signs box23068_15_gram228_run0 0 0 0 5 (199727029291400) false = box23068_15_gram228_left := by decide +kernel

private def box23068_15_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram228_run0 0 0 0 5 (199727029291400) true).map Grid.toRows)
private def box23068_15_gram228_right : Option (Grid 12) := box23068_15_gram228_rightRows.map Grid.ofRows
private theorem box23068_15_gram228_right_eq : splitChild? row23068Orientation.signs box23068_15_gram228_run0 0 0 0 5 (199727029291400) true = box23068_15_gram228_right := by decide +kernel

private def box23068_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram228_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_15_gram229_run0 : Option (Grid 12) := box23068_15_gram229_run0Rows.map Grid.ofRows
private theorem box23068_15_gram229_run0_eq : (box23068_15_gram228_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_15_gram229_run0 := by decide +kernel

private theorem box23068_15_gram229_run : box23068_15_gram228_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_15_gram229_run0 :=
  box23068_15_gram229_run0_eq

def box23068_15_gram229 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_15_gram229_checked : box23068_15_gram229.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram228_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram229_run (by decide +kernel)

private def box23068_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram228_right.bind (run row23068Orientation.signs 21 0x745375327132321021533210215343513210215354b1b46032102153b96032102153b051325021505310))).map Grid.toRows)
private def box23068_15_gram230_run0 : Option (Grid 12) := box23068_15_gram230_run0Rows.map Grid.ofRows
private theorem box23068_15_gram230_run0_eq : (box23068_15_gram228_right.bind (run row23068Orientation.signs 21 0x745375327132321021533210215343513210215354b1b46032102153b96032102153b051325021505310)) = box23068_15_gram230_run0 := by decide +kernel

private theorem box23068_15_gram230_run : box23068_15_gram228_right.bind (run row23068Orientation.signs 21 0x745375327132321021533210215343513210215354b1b46032102153b96032102153b051325021505310) = box23068_15_gram230_run0 :=
  box23068_15_gram230_run0_eq

private def box23068_15_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram230_run0 0 0 1 11 (118351776598054) false).map Grid.toRows)
private def box23068_15_gram230_left : Option (Grid 12) := box23068_15_gram230_leftRows.map Grid.ofRows
private theorem box23068_15_gram230_left_eq : splitChild? row23068Orientation.signs box23068_15_gram230_run0 0 0 1 11 (118351776598054) false = box23068_15_gram230_left := by decide +kernel

private def box23068_15_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram230_run0 0 0 1 11 (118351776598054) true).map Grid.toRows)
private def box23068_15_gram230_right : Option (Grid 12) := box23068_15_gram230_rightRows.map Grid.ofRows
private theorem box23068_15_gram230_right_eq : splitChild? row23068Orientation.signs box23068_15_gram230_run0 0 0 1 11 (118351776598054) true = box23068_15_gram230_right := by decide +kernel

private def box23068_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram230_left.bind (run row23068Orientation.signs 32 0x719474b1b781b751719474b1b781b751a385719474b1b781a581b751b4607194a18474b154b140b1b781b7518451b460719474b154b140b1b781b751b460719474b140b1b781b751b460719474b140b1b781b751b460719474b1b781b751719474b140b1b781b751b460719474b140b1b781b460719474b140b191b0b4607194b753875385b140b1b781b381b351b05191b0))).map Grid.toRows)
private def box23068_15_gram231_run0 : Option (Grid 12) := box23068_15_gram231_run0Rows.map Grid.ofRows
private theorem box23068_15_gram231_run0_eq : (box23068_15_gram230_left.bind (run row23068Orientation.signs 32 0x719474b1b781b751719474b1b781b751a385719474b1b781a581b751b4607194a18474b154b140b1b781b7518451b460719474b154b140b1b781b751b460719474b140b1b781b751b460719474b140b1b781b751b460719474b1b781b751719474b140b1b781b751b460719474b140b1b781b460719474b140b191b0b4607194b753875385b140b1b781b381b351b05191b0)) = box23068_15_gram231_run0 := by decide +kernel

private def box23068_15_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram231_run0.bind (run row23068Orientation.signs 32 0x719474b1b781b751719474b1b781b751a385719474b1b781a581b751b4607194a18474b154b140b1b781b7518451b460719474b154b140b1b781b751b460719474b140b1b781b751b460719474b140b1b781))).map Grid.toRows)
private def box23068_15_gram231_run32 : Option (Grid 12) := box23068_15_gram231_run32Rows.map Grid.ofRows
private theorem box23068_15_gram231_run32_eq : (box23068_15_gram231_run0.bind (run row23068Orientation.signs 32 0x719474b1b781b751719474b1b781b751a385719474b1b781a581b751b4607194a18474b154b140b1b781b7518451b460719474b154b140b1b781b751b460719474b140b1b781b751b460719474b140b1b781)) = box23068_15_gram231_run32 := by decide +kernel

private def box23068_15_gram231_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram231_run32.bind (run row23068Orientation.signs 9 0x719474b1b781b751719474b1b781b751a385))).map Grid.toRows)
private def box23068_15_gram231_run64 : Option (Grid 12) := box23068_15_gram231_run64Rows.map Grid.ofRows
private theorem box23068_15_gram231_run64_eq : (box23068_15_gram231_run32.bind (run row23068Orientation.signs 9 0x719474b1b781b751719474b1b781b751a385)) = box23068_15_gram231_run64 := by decide +kernel

private theorem box23068_15_gram231_run : box23068_15_gram230_left.bind (run row23068Orientation.signs 73 0x719474b1b781b751719474b1b781b751a385719474b1b781a581b751b4607194a18474b154b140b1b781b7518451b460719474b154b140b1b781b751b460719474b140b1b781b751b460719474b140b1b781b751b460719474b1b781b751719474b140b1b781b751b460719474b140b1b781b460719474b140b191b0b4607194b753875385b140b1b781b381b351b05191b0) = box23068_15_gram231_run64 :=
  run_from_eq row23068Orientation.signs 32 41 0x719474b1b781b751719474b1b781b751a385719474b1b781a581b751b4607194a18474b154b140b1b781b7518451b460719474b154b140b1b781b751b460719474b140b1b781b751b460719474b140b1b781b751b460719474b1b781b751719474b140b1b781b751b460719474b140b1b781b460719474b140b191b0b4607194b753875385b140b1b781b381b351b05191b0 box23068_15_gram231_run0_eq (run_from_eq row23068Orientation.signs 32 9 0x719474b1b781b751719474b1b781b751a385719474b1b781a581b751b4607194a18474b154b140b1b781b7518451b460719474b154b140b1b781b751b460719474b140b1b781b751b460719474b140b1b781 box23068_15_gram231_run32_eq (box23068_15_gram231_run64_eq))

private def box23068_15_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram231_run64 0 0 0 5 (204712943470419) false).map Grid.toRows)
private def box23068_15_gram231_left : Option (Grid 12) := box23068_15_gram231_leftRows.map Grid.ofRows
private theorem box23068_15_gram231_left_eq : splitChild? row23068Orientation.signs box23068_15_gram231_run64 0 0 0 5 (204712943470419) false = box23068_15_gram231_left := by decide +kernel

private def box23068_15_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_15_gram231_run64 0 0 0 5 (204712943470419) true).map Grid.toRows)
private def box23068_15_gram231_right : Option (Grid 12) := box23068_15_gram231_rightRows.map Grid.ofRows
private theorem box23068_15_gram231_right_eq : splitChild? row23068Orientation.signs box23068_15_gram231_run64 0 0 0 5 (204712943470419) true = box23068_15_gram231_right := by decide +kernel

private def box23068_15_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram231_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_15_gram232_run0 : Option (Grid 12) := box23068_15_gram232_run0Rows.map Grid.ofRows
private theorem box23068_15_gram232_run0_eq : (box23068_15_gram231_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_15_gram232_run0 := by decide +kernel

private theorem box23068_15_gram232_run : box23068_15_gram231_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_15_gram232_run0 :=
  box23068_15_gram232_run0_eq

def box23068_15_gram232 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_15_gram232_checked : box23068_15_gram232.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram231_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram232_run (by decide +kernel)

private def box23068_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram231_right.bind (run row23068Orientation.signs 28 0x81b585a4a57354737453753284b154b1b4714371b751b7417321b4603210a3857194a57374537532713240b14351b0517321325021505310))).map Grid.toRows)
private def box23068_15_gram233_run0 : Option (Grid 12) := box23068_15_gram233_run0Rows.map Grid.ofRows
private theorem box23068_15_gram233_run0_eq : (box23068_15_gram231_right.bind (run row23068Orientation.signs 28 0x81b585a4a57354737453753284b154b1b4714371b751b7417321b4603210a3857194a57374537532713240b14351b0517321325021505310)) = box23068_15_gram233_run0 := by decide +kernel

private theorem box23068_15_gram233_run : box23068_15_gram231_right.bind (run row23068Orientation.signs 28 0x81b585a4a57354737453753284b154b1b4714371b751b7417321b4603210a3857194a57374537532713240b14351b0517321325021505310) = box23068_15_gram233_run0 :=
  box23068_15_gram233_run0_eq

def box23068_15_gram233 : Tree 12 := .close 28 0x81b585a4a57354737453753284b154b1b4714371b751b7417321b4603210a3857194a57374537532713240b14351b0517321325021505310
private theorem box23068_15_gram233_checked : box23068_15_gram233.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram231_right = true :=
  Tree.checkToFrom_close_eq box23068_15_gram233_run (by decide +kernel)

def box23068_15_gram231 : Tree 12 := .split 73 0x719474b1b781b751719474b1b781b751a385719474b1b781a581b751b4607194a18474b154b140b1b781b7518451b460719474b154b140b1b781b751b460719474b140b1b781b751b460719474b140b1b781b751b460719474b1b781b751719474b140b1b781b751b460719474b140b1b781b460719474b140b191b0b4607194b753875385b140b1b781b381b351b05191b0 0 5 (204712943470419) box23068_15_gram232 box23068_15_gram233
private theorem box23068_15_gram231_checked : box23068_15_gram231.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram230_left = true :=
  Tree.checkToFrom_split_eq box23068_15_gram231_run box23068_15_gram231_left_eq box23068_15_gram231_right_eq box23068_15_gram232_checked box23068_15_gram233_checked

private def box23068_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram230_right.bind (run row23068Orientation.signs 3 0x853181b585b1))).map Grid.toRows)
private def box23068_15_gram234_run0 : Option (Grid 12) := box23068_15_gram234_run0Rows.map Grid.ofRows
private theorem box23068_15_gram234_run0_eq : (box23068_15_gram230_right.bind (run row23068Orientation.signs 3 0x853181b585b1)) = box23068_15_gram234_run0 := by decide +kernel

private theorem box23068_15_gram234_run : box23068_15_gram230_right.bind (run row23068Orientation.signs 3 0x853181b585b1) = box23068_15_gram234_run0 :=
  box23068_15_gram234_run0_eq

def box23068_15_gram234 : Tree 12 := .close 3 0x853181b585b1
private theorem box23068_15_gram234_checked : box23068_15_gram234.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram230_right = true :=
  Tree.checkToFrom_close_eq box23068_15_gram234_run (by decide +kernel)

def box23068_15_gram230 : Tree 12 := .split 21 0x745375327132321021533210215343513210215354b1b46032102153b96032102153b051325021505310 1 11 (118351776598054) box23068_15_gram231 box23068_15_gram234
private theorem box23068_15_gram230_checked : box23068_15_gram230.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram228_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram230_run box23068_15_gram230_left_eq box23068_15_gram230_right_eq box23068_15_gram231_checked box23068_15_gram234_checked

def box23068_15_gram228 : Tree 12 := .split 3 0xa3b8b3515310 0 5 (199727029291400) box23068_15_gram229 box23068_15_gram230
private theorem box23068_15_gram228_checked : box23068_15_gram228.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram226_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram228_run box23068_15_gram228_left_eq box23068_15_gram228_right_eq box23068_15_gram229_checked box23068_15_gram230_checked

def box23068_15_gram226 : Tree 12 := .split 7 0x85b1b185718385b181b5b185ba81 0 5 (189755200933362) box23068_15_gram227 box23068_15_gram228
theorem box23068_15_gram226_checked : box23068_15_gram226.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram146_right = true :=
  Tree.checkToFrom_split_eq box23068_15_gram226_run box23068_15_gram226_left_eq box23068_15_gram226_right_eq box23068_15_gram227_checked box23068_15_gram228_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box04.Bounds

/-! # Gram checks for row 30300 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram78_right.bind (run row30300Orientation.signs 2 0xb465a654))).map Grid.toRows)
private def box30300_4_gram106_run0 : Option (Grid 12) := box30300_4_gram106_run0Rows.map Grid.ofRows
private theorem box30300_4_gram106_run0_eq : (box30300_4_gram78_right.bind (run row30300Orientation.signs 2 0xb465a654)) = box30300_4_gram106_run0 := by decide +kernel

private theorem box30300_4_gram106_run : box30300_4_gram78_right.bind (run row30300Orientation.signs 2 0xb465a654) = box30300_4_gram106_run0 :=
  box30300_4_gram106_run0_eq

private def box30300_4_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram106_run0 0 0 5 6 (107469102229435) false).map Grid.toRows)
private def box30300_4_gram106_left : Option (Grid 12) := box30300_4_gram106_leftRows.map Grid.ofRows
private theorem box30300_4_gram106_left_eq : splitChild? row30300Orientation.signs box30300_4_gram106_run0 0 0 5 6 (107469102229435) false = box30300_4_gram106_left := by decide +kernel

private def box30300_4_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram106_run0 0 0 5 6 (107469102229435) true).map Grid.toRows)
private def box30300_4_gram106_right : Option (Grid 12) := box30300_4_gram106_rightRows.map Grid.ofRows
private theorem box30300_4_gram106_right_eq : splitChild? row30300Orientation.signs box30300_4_gram106_run0 0 0 5 6 (107469102229435) true = box30300_4_gram106_right := by decide +kernel

private def box30300_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram106_left.bind (run row30300Orientation.signs 3 0xb28682658564))).map Grid.toRows)
private def box30300_4_gram107_run0 : Option (Grid 12) := box30300_4_gram107_run0Rows.map Grid.ofRows
private theorem box30300_4_gram107_run0_eq : (box30300_4_gram106_left.bind (run row30300Orientation.signs 3 0xb28682658564)) = box30300_4_gram107_run0 := by decide +kernel

private theorem box30300_4_gram107_run : box30300_4_gram106_left.bind (run row30300Orientation.signs 3 0xb28682658564) = box30300_4_gram107_run0 :=
  box30300_4_gram107_run0_eq

private def box30300_4_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram107_run0 0 0 5 6 (92678072712600) false).map Grid.toRows)
private def box30300_4_gram107_left : Option (Grid 12) := box30300_4_gram107_leftRows.map Grid.ofRows
private theorem box30300_4_gram107_left_eq : splitChild? row30300Orientation.signs box30300_4_gram107_run0 0 0 5 6 (92678072712600) false = box30300_4_gram107_left := by decide +kernel

private def box30300_4_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram107_run0 0 0 5 6 (92678072712600) true).map Grid.toRows)
private def box30300_4_gram107_right : Option (Grid 12) := box30300_4_gram107_rightRows.map Grid.ofRows
private theorem box30300_4_gram107_right_eq : splitChild? row30300Orientation.signs box30300_4_gram107_run0 0 0 5 6 (92678072712600) true = box30300_4_gram107_right := by decide +kernel

private def box30300_4_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram107_left.bind (run row30300Orientation.signs 16 0x936193b8b361312021656184a6b181968195b19421948564965491545486b165))).map Grid.toRows)
private def box30300_4_gram108_run0 : Option (Grid 12) := box30300_4_gram108_run0Rows.map Grid.ofRows
private theorem box30300_4_gram108_run0_eq : (box30300_4_gram107_left.bind (run row30300Orientation.signs 16 0x936193b8b361312021656184a6b181968195b19421948564965491545486b165)) = box30300_4_gram108_run0 := by decide +kernel

private theorem box30300_4_gram108_run : box30300_4_gram107_left.bind (run row30300Orientation.signs 16 0x936193b8b361312021656184a6b181968195b19421948564965491545486b165) = box30300_4_gram108_run0 :=
  box30300_4_gram108_run0_eq

private def box30300_4_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram108_run0 0 0 4 5 (122528281035093) false).map Grid.toRows)
private def box30300_4_gram108_left : Option (Grid 12) := box30300_4_gram108_leftRows.map Grid.ofRows
private theorem box30300_4_gram108_left_eq : splitChild? row30300Orientation.signs box30300_4_gram108_run0 0 0 4 5 (122528281035093) false = box30300_4_gram108_left := by decide +kernel

private def box30300_4_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram108_run0 0 0 4 5 (122528281035093) true).map Grid.toRows)
private def box30300_4_gram108_right : Option (Grid 12) := box30300_4_gram108_rightRows.map Grid.ofRows
private theorem box30300_4_gram108_right_eq : splitChild? row30300Orientation.signs box30300_4_gram108_run0 0 0 4 5 (122528281035093) true = box30300_4_gram108_right := by decide +kernel

private def box30300_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram108_left.bind (run row30300Orientation.signs 32 0x75ba63a897b5a195746575a4a942a6b1ba61a3619251a195746575a42194a942934292514251312075ba96b8b59853987465a265216575a4618498548154a6b1ba6181957465b165b1946194219461848564965491548154))).map Grid.toRows)
private def box30300_4_gram109_run0 : Option (Grid 12) := box30300_4_gram109_run0Rows.map Grid.ofRows
private theorem box30300_4_gram109_run0_eq : (box30300_4_gram108_left.bind (run row30300Orientation.signs 32 0x75ba63a897b5a195746575a4a942a6b1ba61a3619251a195746575a42194a942934292514251312075ba96b8b59853987465a265216575a4618498548154a6b1ba6181957465b165b1946194219461848564965491548154)) = box30300_4_gram109_run0 := by decide +kernel

private def box30300_4_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram109_run0.bind (run row30300Orientation.signs 12 0x75ba63a897b5a195746575a4a942a6b1ba61a3619251a195))).map Grid.toRows)
private def box30300_4_gram109_run32 : Option (Grid 12) := box30300_4_gram109_run32Rows.map Grid.ofRows
private theorem box30300_4_gram109_run32_eq : (box30300_4_gram109_run0.bind (run row30300Orientation.signs 12 0x75ba63a897b5a195746575a4a942a6b1ba61a3619251a195)) = box30300_4_gram109_run32 := by decide +kernel

private theorem box30300_4_gram109_run : box30300_4_gram108_left.bind (run row30300Orientation.signs 44 0x75ba63a897b5a195746575a4a942a6b1ba61a3619251a195746575a42194a942934292514251312075ba96b8b59853987465a265216575a4618498548154a6b1ba6181957465b165b1946194219461848564965491548154) = box30300_4_gram109_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x75ba63a897b5a195746575a4a942a6b1ba61a3619251a195746575a42194a942934292514251312075ba96b8b59853987465a265216575a4618498548154a6b1ba6181957465b165b1946194219461848564965491548154 box30300_4_gram109_run0_eq (box30300_4_gram109_run32_eq)

private def box30300_4_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram109_run32 0 0 5 6 (85282557954183) false).map Grid.toRows)
private def box30300_4_gram109_left : Option (Grid 12) := box30300_4_gram109_leftRows.map Grid.ofRows
private theorem box30300_4_gram109_left_eq : splitChild? row30300Orientation.signs box30300_4_gram109_run32 0 0 5 6 (85282557954183) false = box30300_4_gram109_left := by decide +kernel

private def box30300_4_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_4_gram109_run32 0 0 5 6 (85282557954183) true).map Grid.toRows)
private def box30300_4_gram109_right : Option (Grid 12) := box30300_4_gram109_rightRows.map Grid.ofRows
private theorem box30300_4_gram109_right_eq : splitChild? row30300Orientation.signs box30300_4_gram109_run32 0 0 5 6 (85282557954183) true = box30300_4_gram109_right := by decide +kernel

private def box30300_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram109_left.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a798649732b361a361936192513240312063a893b7b3a772b697b581959685b265b165216575a472a431a461942194618498644382a6b1b361a36192514251405150213240312075ba74b963a8b59897b5a1958195968574654365b1653165216575a461849864a9548154a94253425042a3615361425140515021312075bab598968574658265216575a461948564))).map Grid.toRows)
private def box30300_4_gram110_run0 : Option (Grid 12) := box30300_4_gram110_run0Rows.map Grid.ofRows
private theorem box30300_4_gram110_run0_eq : (box30300_4_gram109_left.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a798649732b361a361936192513240312063a893b7b3a772b697b581959685b265b165216575a472a431a461942194618498644382a6b1b361a36192514251405150213240312075ba74b963a8b59897b5a1958195968574654365b1653165216575a461849864a9548154a94253425042a3615361425140515021312075bab598968574658265216575a461948564)) = box30300_4_gram110_run0 := by decide +kernel

private def box30300_4_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram110_run0.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a798649732b361a361936192513240312063a893b7b3a772b697b581959685b265b165216575a472a431a461942194618498644382a6b1b361a36192514251405150213240312075ba74b963a8b598))).map Grid.toRows)
private def box30300_4_gram110_run32 : Option (Grid 12) := box30300_4_gram110_run32Rows.map Grid.ofRows
private theorem box30300_4_gram110_run32_eq : (box30300_4_gram110_run0.bind (run row30300Orientation.signs 32 0x31203298319893b7b3a798649732b361a361936192513240312063a893b7b3a772b697b581959685b265b165216575a472a431a461942194618498644382a6b1b361a36192514251405150213240312075ba74b963a8b598)) = box30300_4_gram110_run32 := by decide +kernel

private def box30300_4_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram110_run32.bind (run row30300Orientation.signs 12 0x31203298319893b7b3a798649732b361a361936192513240))).map Grid.toRows)
private def box30300_4_gram110_run64 : Option (Grid 12) := box30300_4_gram110_run64Rows.map Grid.ofRows
private theorem box30300_4_gram110_run64_eq : (box30300_4_gram110_run32.bind (run row30300Orientation.signs 12 0x31203298319893b7b3a798649732b361a361936192513240)) = box30300_4_gram110_run64 := by decide +kernel

private theorem box30300_4_gram110_run : box30300_4_gram109_left.bind (run row30300Orientation.signs 76 0x31203298319893b7b3a798649732b361a361936192513240312063a893b7b3a772b697b581959685b265b165216575a472a431a461942194618498644382a6b1b361a36192514251405150213240312075ba74b963a8b59897b5a1958195968574654365b1653165216575a461849864a9548154a94253425042a3615361425140515021312075bab598968574658265216575a461948564) = box30300_4_gram110_run64 :=
  run_from_eq row30300Orientation.signs 32 44 0x31203298319893b7b3a798649732b361a361936192513240312063a893b7b3a772b697b581959685b265b165216575a472a431a461942194618498644382a6b1b361a36192514251405150213240312075ba74b963a8b59897b5a1958195968574654365b1653165216575a461849864a9548154a94253425042a3615361425140515021312075bab598968574658265216575a461948564 box30300_4_gram110_run0_eq (run_from_eq row30300Orientation.signs 32 12 0x31203298319893b7b3a798649732b361a361936192513240312063a893b7b3a772b697b581959685b265b165216575a472a431a461942194618498644382a6b1b361a36192514251405150213240312075ba74b963a8b598 box30300_4_gram110_run32_eq (box30300_4_gram110_run64_eq))

def box30300_4_gram110 : Tree 12 := .close 76 0x31203298319893b7b3a798649732b361a361936192513240312063a893b7b3a772b697b581959685b265b165216575a472a431a461942194618498644382a6b1b361a36192514251405150213240312075ba74b963a8b59897b5a1958195968574654365b1653165216575a461849864a9548154a94253425042a3615361425140515021312075bab598968574658265216575a461948564
private theorem box30300_4_gram110_checked : box30300_4_gram110.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram109_left = true :=
  Tree.checkToFrom_close_eq box30300_4_gram110_run (by decide +kernel)

private def box30300_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram109_right.bind (run row30300Orientation.signs 32 0x21303298319893b73196b37697b58195b3859285216575a461849854815476a193615361312075ba63a853a8b59893b73196b37676a581957195b86574658265216575a4619498648564a6549654b361))).map Grid.toRows)
private def box30300_4_gram111_run0 : Option (Grid 12) := box30300_4_gram111_run0Rows.map Grid.ofRows
private theorem box30300_4_gram111_run0_eq : (box30300_4_gram109_right.bind (run row30300Orientation.signs 32 0x21303298319893b73196b37697b58195b3859285216575a461849854815476a193615361312075ba63a853a8b59893b73196b37676a581957195b86574658265216575a4619498648564a6549654b361)) = box30300_4_gram111_run0 := by decide +kernel

private def box30300_4_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram111_run0.bind (run row30300Orientation.signs 8 0x21303298319893b73196b37697b58195))).map Grid.toRows)
private def box30300_4_gram111_run32 : Option (Grid 12) := box30300_4_gram111_run32Rows.map Grid.ofRows
private theorem box30300_4_gram111_run32_eq : (box30300_4_gram111_run0.bind (run row30300Orientation.signs 8 0x21303298319893b73196b37697b58195)) = box30300_4_gram111_run32 := by decide +kernel

private theorem box30300_4_gram111_run : box30300_4_gram109_right.bind (run row30300Orientation.signs 40 0x21303298319893b73196b37697b58195b3859285216575a461849854815476a193615361312075ba63a853a8b59893b73196b37676a581957195b86574658265216575a4619498648564a6549654b361) = box30300_4_gram111_run32 :=
  run_from_eq row30300Orientation.signs 32 8 0x21303298319893b73196b37697b58195b3859285216575a461849854815476a193615361312075ba63a853a8b59893b73196b37676a581957195b86574658265216575a4619498648564a6549654b361 box30300_4_gram111_run0_eq (box30300_4_gram111_run32_eq)

def box30300_4_gram111 : Tree 12 := .close 40 0x21303298319893b73196b37697b58195b3859285216575a461849854815476a193615361312075ba63a853a8b59893b73196b37676a581957195b86574658265216575a4619498648564a6549654b361
private theorem box30300_4_gram111_checked : box30300_4_gram111.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram109_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram111_run (by decide +kernel)

def box30300_4_gram109 : Tree 12 := .split 44 0x75ba63a897b5a195746575a4a942a6b1ba61a3619251a195746575a42194a942934292514251312075ba96b8b59853987465a265216575a4618498548154a6b1ba6181957465b165b1946194219461848564965491548154 5 6 (85282557954183) box30300_4_gram110 box30300_4_gram111
private theorem box30300_4_gram109_checked : box30300_4_gram109.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram108_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram109_run box30300_4_gram109_left_eq box30300_4_gram109_right_eq box30300_4_gram110_checked box30300_4_gram111_checked

private def box30300_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram108_right.bind (run row30300Orientation.signs 30 0x93b7b37697b576b576a5b38575a4936153613140312075ba63a853a8b5985398a37674652165619465846184ba6498648564a6549654915481544051))).map Grid.toRows)
private def box30300_4_gram112_run0 : Option (Grid 12) := box30300_4_gram112_run0Rows.map Grid.ofRows
private theorem box30300_4_gram112_run0_eq : (box30300_4_gram108_right.bind (run row30300Orientation.signs 30 0x93b7b37697b576b576a5b38575a4936153613140312075ba63a853a8b5985398a37674652165619465846184ba6498648564a6549654915481544051)) = box30300_4_gram112_run0 := by decide +kernel

private theorem box30300_4_gram112_run : box30300_4_gram108_right.bind (run row30300Orientation.signs 30 0x93b7b37697b576b576a5b38575a4936153613140312075ba63a853a8b5985398a37674652165619465846184ba6498648564a6549654915481544051) = box30300_4_gram112_run0 :=
  box30300_4_gram112_run0_eq

def box30300_4_gram112 : Tree 12 := .close 30 0x93b7b37697b576b576a5b38575a4936153613140312075ba63a853a8b5985398a37674652165619465846184ba6498648564a6549654915481544051
private theorem box30300_4_gram112_checked : box30300_4_gram112.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram108_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram112_run (by decide +kernel)

def box30300_4_gram108 : Tree 12 := .split 16 0x936193b8b361312021656184a6b181968195b19421948564965491545486b165 4 5 (122528281035093) box30300_4_gram109 box30300_4_gram112
private theorem box30300_4_gram108_checked : box30300_4_gram108.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram107_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram108_run box30300_4_gram108_left_eq box30300_4_gram108_right_eq box30300_4_gram109_checked box30300_4_gram112_checked

private def box30300_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram107_right.bind (run row30300Orientation.signs 32 0x3210329893a731a771a67196a37697b5a6b5a1b576a57195ba85a985a68592858265216575a4b594b194619421946584856498549654915475ba54b9b598ba86b46574658564a654))).map Grid.toRows)
private def box30300_4_gram113_run0 : Option (Grid 12) := box30300_4_gram113_run0Rows.map Grid.ofRows
private theorem box30300_4_gram113_run0_eq : (box30300_4_gram107_right.bind (run row30300Orientation.signs 32 0x3210329893a731a771a67196a37697b5a6b5a1b576a57195ba85a985a68592858265216575a4b594b194619421946584856498549654915475ba54b9b598ba86b46574658564a654)) = box30300_4_gram113_run0 := by decide +kernel

private def box30300_4_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram113_run0.bind (run row30300Orientation.signs 4 0x3210329893a731a7))).map Grid.toRows)
private def box30300_4_gram113_run32 : Option (Grid 12) := box30300_4_gram113_run32Rows.map Grid.ofRows
private theorem box30300_4_gram113_run32_eq : (box30300_4_gram113_run0.bind (run row30300Orientation.signs 4 0x3210329893a731a7)) = box30300_4_gram113_run32 := by decide +kernel

private theorem box30300_4_gram113_run : box30300_4_gram107_right.bind (run row30300Orientation.signs 36 0x3210329893a731a771a67196a37697b5a6b5a1b576a57195ba85a985a68592858265216575a4b594b194619421946584856498549654915475ba54b9b598ba86b46574658564a654) = box30300_4_gram113_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x3210329893a731a771a67196a37697b5a6b5a1b576a57195ba85a985a68592858265216575a4b594b194619421946584856498549654915475ba54b9b598ba86b46574658564a654 box30300_4_gram113_run0_eq (box30300_4_gram113_run32_eq)

def box30300_4_gram113 : Tree 12 := .close 36 0x3210329893a731a771a67196a37697b5a6b5a1b576a57195ba85a985a68592858265216575a4b594b194619421946584856498549654915475ba54b9b598ba86b46574658564a654
private theorem box30300_4_gram113_checked : box30300_4_gram113.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram107_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram113_run (by decide +kernel)

def box30300_4_gram107 : Tree 12 := .split 3 0xb28682658564 5 6 (92678072712600) box30300_4_gram108 box30300_4_gram113
private theorem box30300_4_gram107_checked : box30300_4_gram107.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram106_left = true :=
  Tree.checkToFrom_split_eq box30300_4_gram107_run box30300_4_gram107_left_eq box30300_4_gram107_right_eq box30300_4_gram108_checked box30300_4_gram113_checked

private def box30300_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_4_gram106_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_4_gram114_run0 : Option (Grid 12) := box30300_4_gram114_run0Rows.map Grid.ofRows
private theorem box30300_4_gram114_run0_eq : (box30300_4_gram106_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_4_gram114_run0 := by decide +kernel

private theorem box30300_4_gram114_run : box30300_4_gram106_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_4_gram114_run0 :=
  box30300_4_gram114_run0_eq

def box30300_4_gram114 : Tree 12 := .close 1 0x6054
private theorem box30300_4_gram114_checked : box30300_4_gram114.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram106_right = true :=
  Tree.checkToFrom_close_eq box30300_4_gram114_run (by decide +kernel)

def box30300_4_gram106 : Tree 12 := .split 2 0xb465a654 5 6 (107469102229435) box30300_4_gram107 box30300_4_gram114
theorem box30300_4_gram106_checked : box30300_4_gram106.checkToFrom row30300Orientation.signs (fun _ => false) box30300_4_gram78_right = true :=
  Tree.checkToFrom_split_eq box30300_4_gram106_run box30300_4_gram106_left_eq box30300_4_gram106_right_eq box30300_4_gram107_checked box30300_4_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

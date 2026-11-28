module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

/-! # Gram checks for row 19941 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram108_right.bind (run row19941Orientation.signs 14 0x6532b6714371632071838173605250b1b073708187b381b3b731b031))).map Grid.toRows)
private def box19941_13_gram132_run0 : Option (Grid 12) := box19941_13_gram132_run0Rows.map Grid.ofRows
private theorem box19941_13_gram132_run0_eq : (box19941_13_gram108_right.bind (run row19941Orientation.signs 14 0x6532b6714371632071838173605250b1b073708187b381b3b731b031)) = box19941_13_gram132_run0 := by decide +kernel

private theorem box19941_13_gram132_run : box19941_13_gram108_right.bind (run row19941Orientation.signs 14 0x6532b6714371632071838173605250b1b073708187b381b3b731b031) = box19941_13_gram132_run0 :=
  box19941_13_gram132_run0_eq

private def box19941_13_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram132_run0 0 0 4 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram132_left : Option (Grid 12) := box19941_13_gram132_leftRows.map Grid.ofRows
private theorem box19941_13_gram132_left_eq : splitChild? row19941Orientation.signs box19941_13_gram132_run0 0 0 4 11 (43826215105809) false = box19941_13_gram132_left := by decide +kernel

private def box19941_13_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram132_run0 0 0 4 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram132_right : Option (Grid 12) := box19941_13_gram132_rightRows.map Grid.ofRows
private theorem box19941_13_gram132_right_eq : splitChild? row19941Orientation.signs box19941_13_gram132_run0 0 0 4 11 (43826215105809) true = box19941_13_gram132_right := by decide +kernel

private def box19941_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram132_left.bind (run row19941Orientation.signs 32 0x80949062605292719761723184b021306120321060b450b480737253615321535362403164b0b6a763a775b470b491a4a974a1b387a374a3a673605297814371a34174baa9b4a1b450b4918454b143b184b0))).map Grid.toRows)
private def box19941_13_gram133_run0 : Option (Grid 12) := box19941_13_gram133_run0Rows.map Grid.ofRows
private theorem box19941_13_gram133_run0_eq : (box19941_13_gram132_left.bind (run row19941Orientation.signs 32 0x80949062605292719761723184b021306120321060b450b480737253615321535362403164b0b6a763a775b470b491a4a974a1b387a374a3a673605297814371a34174baa9b4a1b450b4918454b143b184b0)) = box19941_13_gram133_run0 := by decide +kernel

private def box19941_13_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram133_run0.bind (run row19941Orientation.signs 9 0x80949062605292719761723184b021306120))).map Grid.toRows)
private def box19941_13_gram133_run32 : Option (Grid 12) := box19941_13_gram133_run32Rows.map Grid.ofRows
private theorem box19941_13_gram133_run32_eq : (box19941_13_gram133_run0.bind (run row19941Orientation.signs 9 0x80949062605292719761723184b021306120)) = box19941_13_gram133_run32 := by decide +kernel

private theorem box19941_13_gram133_run : box19941_13_gram132_left.bind (run row19941Orientation.signs 41 0x80949062605292719761723184b021306120321060b450b480737253615321535362403164b0b6a763a775b470b491a4a974a1b387a374a3a673605297814371a34174baa9b4a1b450b4918454b143b184b0) = box19941_13_gram133_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x80949062605292719761723184b021306120321060b450b480737253615321535362403164b0b6a763a775b470b491a4a974a1b387a374a3a673605297814371a34174baa9b4a1b450b4918454b143b184b0 box19941_13_gram133_run0_eq (box19941_13_gram133_run32_eq)

def box19941_13_gram133 : Tree 12 := .close 41 0x80949062605292719761723184b021306120321060b450b480737253615321535362403164b0b6a763a775b470b491a4a974a1b387a374a3a673605297814371a34174baa9b4a1b450b4918454b143b184b0
private theorem box19941_13_gram133_checked : box19941_13_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram132_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram133_run (by decide +kernel)

private def box19941_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram132_right.bind (run row19941Orientation.signs 32 0x843184904310409880948173906292719761403184b0612061b460b491748073725397819081b67143718731903164b06120b6a775b4917471838173a653605250b19781a341403174baa5b4a1b4918487b381b370b3b07354b143b1b34184b0))).map Grid.toRows)
private def box19941_13_gram134_run0 : Option (Grid 12) := box19941_13_gram134_run0Rows.map Grid.ofRows
private theorem box19941_13_gram134_run0_eq : (box19941_13_gram132_right.bind (run row19941Orientation.signs 32 0x843184904310409880948173906292719761403184b0612061b460b491748073725397819081b67143718731903164b06120b6a775b4917471838173a653605250b19781a341403174baa5b4a1b4918487b381b370b3b07354b143b1b34184b0)) = box19941_13_gram134_run0 := by decide +kernel

private def box19941_13_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram134_run0.bind (run row19941Orientation.signs 16 0x843184904310409880948173906292719761403184b0612061b460b491748073))).map Grid.toRows)
private def box19941_13_gram134_run32 : Option (Grid 12) := box19941_13_gram134_run32Rows.map Grid.ofRows
private theorem box19941_13_gram134_run32_eq : (box19941_13_gram134_run0.bind (run row19941Orientation.signs 16 0x843184904310409880948173906292719761403184b0612061b460b491748073)) = box19941_13_gram134_run32 := by decide +kernel

private theorem box19941_13_gram134_run : box19941_13_gram132_right.bind (run row19941Orientation.signs 48 0x843184904310409880948173906292719761403184b0612061b460b491748073725397819081b67143718731903164b06120b6a775b4917471838173a653605250b19781a341403174baa5b4a1b4918487b381b370b3b07354b143b1b34184b0) = box19941_13_gram134_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x843184904310409880948173906292719761403184b0612061b460b491748073725397819081b67143718731903164b06120b6a775b4917471838173a653605250b19781a341403174baa5b4a1b4918487b381b370b3b07354b143b1b34184b0 box19941_13_gram134_run0_eq (box19941_13_gram134_run32_eq)

def box19941_13_gram134 : Tree 12 := .close 48 0x843184904310409880948173906292719761403184b0612061b460b491748073725397819081b67143718731903164b06120b6a775b4917471838173a653605250b19781a341403174baa5b4a1b4918487b381b370b3b07354b143b1b34184b0
private theorem box19941_13_gram134_checked : box19941_13_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram132_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram134_run (by decide +kernel)

def box19941_13_gram132 : Tree 12 := .split 14 0x6532b6714371632071838173605250b1b073708187b381b3b731b031 4 11 (43826215105809) box19941_13_gram133 box19941_13_gram134
theorem box19941_13_gram132_checked : box19941_13_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram108_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram132_run box19941_13_gram132_left_eq box19941_13_gram132_right_eq box19941_13_gram133_checked box19941_13_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

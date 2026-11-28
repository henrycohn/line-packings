module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box06.Bounds

/-! # Gram checks for row 27924 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram0_left.bind (run row27924Orientation.signs 3 0x321021308271))).map Grid.toRows)
private def box27924_6_gram1_run0 : Option (Grid 12) := box27924_6_gram1_run0Rows.map Grid.ofRows
private theorem box27924_6_gram1_run0_eq : (box27924_6_gram0_left.bind (run row27924Orientation.signs 3 0x321021308271)) = box27924_6_gram1_run0 := by decide +kernel

private theorem box27924_6_gram1_run : box27924_6_gram0_left.bind (run row27924Orientation.signs 3 0x321021308271) = box27924_6_gram1_run0 :=
  box27924_6_gram1_run0_eq

private def box27924_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram1_run0 0 0 3 7 (81550258884179) false).map Grid.toRows)
private def box27924_6_gram1_left : Option (Grid 12) := box27924_6_gram1_leftRows.map Grid.ofRows
private theorem box27924_6_gram1_left_eq : splitChild? row27924Orientation.signs box27924_6_gram1_run0 0 0 3 7 (81550258884179) false = box27924_6_gram1_left := by decide +kernel

private def box27924_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram1_run0 0 0 3 7 (81550258884179) true).map Grid.toRows)
private def box27924_6_gram1_right : Option (Grid 12) := box27924_6_gram1_rightRows.map Grid.ofRows
private theorem box27924_6_gram1_right_eq : splitChild? row27924Orientation.signs box27924_6_gram1_run0 0 0 3 7 (81550258884179) true = box27924_6_gram1_right := by decide +kernel

private theorem box27924_6_gram2_run : box27924_6_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_6_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_6_gram1_left

private def box27924_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram1_left 0 0 1 7 (-154625329694611) false).map Grid.toRows)
private def box27924_6_gram2_left : Option (Grid 12) := box27924_6_gram2_leftRows.map Grid.ofRows
private theorem box27924_6_gram2_left_eq : splitChild? row27924Orientation.signs box27924_6_gram1_left 0 0 1 7 (-154625329694611) false = box27924_6_gram2_left := by decide +kernel

private def box27924_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram1_left 0 0 1 7 (-154625329694611) true).map Grid.toRows)
private def box27924_6_gram2_right : Option (Grid 12) := box27924_6_gram2_rightRows.map Grid.ofRows
private theorem box27924_6_gram2_right_eq : splitChild? row27924Orientation.signs box27924_6_gram1_left 0 0 1 7 (-154625329694611) true = box27924_6_gram2_right := by decide +kernel

private def box27924_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram2_left.bind (run row27924Orientation.signs 5 0x32102173738282713271))).map Grid.toRows)
private def box27924_6_gram3_run0 : Option (Grid 12) := box27924_6_gram3_run0Rows.map Grid.ofRows
private theorem box27924_6_gram3_run0_eq : (box27924_6_gram2_left.bind (run row27924Orientation.signs 5 0x32102173738282713271)) = box27924_6_gram3_run0 := by decide +kernel

private theorem box27924_6_gram3_run : box27924_6_gram2_left.bind (run row27924Orientation.signs 5 0x32102173738282713271) = box27924_6_gram3_run0 :=
  box27924_6_gram3_run0_eq

def box27924_6_gram3 : Tree 12 := .close 5 0x32102173738282713271
private theorem box27924_6_gram3_checked : box27924_6_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_6_gram3_run (by decide +kernel)

private def box27924_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram2_right.bind (run row27924Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27924_6_gram4_run0 : Option (Grid 12) := box27924_6_gram4_run0Rows.map Grid.ofRows
private theorem box27924_6_gram4_run0_eq : (box27924_6_gram2_right.bind (run row27924Orientation.signs 2 0x85415471)) = box27924_6_gram4_run0 := by decide +kernel

private theorem box27924_6_gram4_run : box27924_6_gram2_right.bind (run row27924Orientation.signs 2 0x85415471) = box27924_6_gram4_run0 :=
  box27924_6_gram4_run0_eq

private def box27924_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram4_run0 0 0 3 7 (50807183485078) false).map Grid.toRows)
private def box27924_6_gram4_left : Option (Grid 12) := box27924_6_gram4_leftRows.map Grid.ofRows
private theorem box27924_6_gram4_left_eq : splitChild? row27924Orientation.signs box27924_6_gram4_run0 0 0 3 7 (50807183485078) false = box27924_6_gram4_left := by decide +kernel

private def box27924_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram4_run0 0 0 3 7 (50807183485078) true).map Grid.toRows)
private def box27924_6_gram4_right : Option (Grid 12) := box27924_6_gram4_rightRows.map Grid.ofRows
private theorem box27924_6_gram4_right_eq : splitChild? row27924Orientation.signs box27924_6_gram4_run0 0 0 3 7 (50807183485078) true = box27924_6_gram4_right := by decide +kernel

private def box27924_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram4_left.bind (run row27924Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27924_6_gram5_run0 : Option (Grid 12) := box27924_6_gram5_run0Rows.map Grid.ofRows
private theorem box27924_6_gram5_run0_eq : (box27924_6_gram4_left.bind (run row27924Orientation.signs 1 0xb753)) = box27924_6_gram5_run0 := by decide +kernel

private theorem box27924_6_gram5_run : box27924_6_gram4_left.bind (run row27924Orientation.signs 1 0xb753) = box27924_6_gram5_run0 :=
  box27924_6_gram5_run0_eq

private def box27924_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram5_run0 0 0 1 7 (-133922175490561) false).map Grid.toRows)
private def box27924_6_gram5_left : Option (Grid 12) := box27924_6_gram5_leftRows.map Grid.ofRows
private theorem box27924_6_gram5_left_eq : splitChild? row27924Orientation.signs box27924_6_gram5_run0 0 0 1 7 (-133922175490561) false = box27924_6_gram5_left := by decide +kernel

private def box27924_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram5_run0 0 0 1 7 (-133922175490561) true).map Grid.toRows)
private def box27924_6_gram5_right : Option (Grid 12) := box27924_6_gram5_rightRows.map Grid.ofRows
private theorem box27924_6_gram5_right_eq : splitChild? row27924Orientation.signs box27924_6_gram5_run0 0 0 1 7 (-133922175490561) true = box27924_6_gram5_right := by decide +kernel

private def box27924_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram5_left.bind (run row27924Orientation.signs 32 0x76b3b75363525321632052736052a28153212130321052735073532121303210527353212130321021303210a5845273a041403185215321435021303210a5418541502121303210b17521735471437132717031))).map Grid.toRows)
private def box27924_6_gram6_run0 : Option (Grid 12) := box27924_6_gram6_run0Rows.map Grid.ofRows
private theorem box27924_6_gram6_run0_eq : (box27924_6_gram5_left.bind (run row27924Orientation.signs 32 0x76b3b75363525321632052736052a28153212130321052735073532121303210527353212130321021303210a5845273a041403185215321435021303210a5418541502121303210b17521735471437132717031)) = box27924_6_gram6_run0 := by decide +kernel

private def box27924_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram6_run0.bind (run row27924Orientation.signs 10 0x76b3b75363525321632052736052a28153212130))).map Grid.toRows)
private def box27924_6_gram6_run32 : Option (Grid 12) := box27924_6_gram6_run32Rows.map Grid.ofRows
private theorem box27924_6_gram6_run32_eq : (box27924_6_gram6_run0.bind (run row27924Orientation.signs 10 0x76b3b75363525321632052736052a28153212130)) = box27924_6_gram6_run32 := by decide +kernel

private theorem box27924_6_gram6_run : box27924_6_gram5_left.bind (run row27924Orientation.signs 42 0x76b3b75363525321632052736052a28153212130321052735073532121303210527353212130321021303210a5845273a041403185215321435021303210a5418541502121303210b17521735471437132717031) = box27924_6_gram6_run32 :=
  run_from_eq row27924Orientation.signs 32 10 0x76b3b75363525321632052736052a28153212130321052735073532121303210527353212130321021303210a5845273a041403185215321435021303210a5418541502121303210b17521735471437132717031 box27924_6_gram6_run0_eq (box27924_6_gram6_run32_eq)

private def box27924_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram6_run32 0 0 3 7 (35435645785528) false).map Grid.toRows)
private def box27924_6_gram6_left : Option (Grid 12) := box27924_6_gram6_leftRows.map Grid.ofRows
private theorem box27924_6_gram6_left_eq : splitChild? row27924Orientation.signs box27924_6_gram6_run32 0 0 3 7 (35435645785528) false = box27924_6_gram6_left := by decide +kernel

private def box27924_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram6_run32 0 0 3 7 (35435645785528) true).map Grid.toRows)
private def box27924_6_gram6_right : Option (Grid 12) := box27924_6_gram6_rightRows.map Grid.ofRows
private theorem box27924_6_gram6_right_eq : splitChild? row27924Orientation.signs box27924_6_gram6_run32 0 0 3 7 (35435645785528) true = box27924_6_gram6_right := by decide +kernel

private def box27924_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram6_left.bind (run row27924Orientation.signs 23 0xa054a5b2a0b2ba62a562a062ba21a2b6b2a6a08465b36573b2735273b0738073b753ba81b39776b39783b873b753))).map Grid.toRows)
private def box27924_6_gram7_run0 : Option (Grid 12) := box27924_6_gram7_run0Rows.map Grid.ofRows
private theorem box27924_6_gram7_run0_eq : (box27924_6_gram6_left.bind (run row27924Orientation.signs 23 0xa054a5b2a0b2ba62a562a062ba21a2b6b2a6a08465b36573b2735273b0738073b753ba81b39776b39783b873b753)) = box27924_6_gram7_run0 := by decide +kernel

private theorem box27924_6_gram7_run : box27924_6_gram6_left.bind (run row27924Orientation.signs 23 0xa054a5b2a0b2ba62a562a062ba21a2b6b2a6a08465b36573b2735273b0738073b753ba81b39776b39783b873b753) = box27924_6_gram7_run0 :=
  box27924_6_gram7_run0_eq

def box27924_6_gram7 : Tree 12 := .close 23 0xa054a5b2a0b2ba62a562a062ba21a2b6b2a6a08465b36573b2735273b0738073b753ba81b39776b39783b873b753
private theorem box27924_6_gram7_checked : box27924_6_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27924_6_gram7_run (by decide +kernel)

private def box27924_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram6_right.bind (run row27924Orientation.signs 22 0xa174a753a562a162a3526152a281532181302130321065b38273527321738073637263526532703232717031))).map Grid.toRows)
private def box27924_6_gram8_run0 : Option (Grid 12) := box27924_6_gram8_run0Rows.map Grid.ofRows
private theorem box27924_6_gram8_run0_eq : (box27924_6_gram6_right.bind (run row27924Orientation.signs 22 0xa174a753a562a162a3526152a281532181302130321065b38273527321738073637263526532703232717031)) = box27924_6_gram8_run0 := by decide +kernel

private theorem box27924_6_gram8_run : box27924_6_gram6_right.bind (run row27924Orientation.signs 22 0xa174a753a562a162a3526152a281532181302130321065b38273527321738073637263526532703232717031) = box27924_6_gram8_run0 :=
  box27924_6_gram8_run0_eq

def box27924_6_gram8 : Tree 12 := .close 22 0xa174a753a562a162a3526152a281532181302130321065b38273527321738073637263526532703232717031
private theorem box27924_6_gram8_checked : box27924_6_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram8_run (by decide +kernel)

def box27924_6_gram6 : Tree 12 := .split 42 0x76b3b75363525321632052736052a28153212130321052735073532121303210527353212130321021303210a5845273a041403185215321435021303210a5418541502121303210b17521735471437132717031 3 7 (35435645785528) box27924_6_gram7 box27924_6_gram8
private theorem box27924_6_gram6_checked : box27924_6_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27924_6_gram6_run box27924_6_gram6_left_eq box27924_6_gram6_right_eq box27924_6_gram7_checked box27924_6_gram8_checked

private def box27924_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram5_right.bind (run row27924Orientation.signs 10 0x91b7b175b7535341321021734371437554715371))).map Grid.toRows)
private def box27924_6_gram9_run0 : Option (Grid 12) := box27924_6_gram9_run0Rows.map Grid.ofRows
private theorem box27924_6_gram9_run0_eq : (box27924_6_gram5_right.bind (run row27924Orientation.signs 10 0x91b7b175b7535341321021734371437554715371)) = box27924_6_gram9_run0 := by decide +kernel

private theorem box27924_6_gram9_run : box27924_6_gram5_right.bind (run row27924Orientation.signs 10 0x91b7b175b7535341321021734371437554715371) = box27924_6_gram9_run0 :=
  box27924_6_gram9_run0_eq

private def box27924_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram9_run0 0 0 3 7 (35435645785528) false).map Grid.toRows)
private def box27924_6_gram9_left : Option (Grid 12) := box27924_6_gram9_leftRows.map Grid.ofRows
private theorem box27924_6_gram9_left_eq : splitChild? row27924Orientation.signs box27924_6_gram9_run0 0 0 3 7 (35435645785528) false = box27924_6_gram9_left := by decide +kernel

private def box27924_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram9_run0 0 0 3 7 (35435645785528) true).map Grid.toRows)
private def box27924_6_gram9_right : Option (Grid 12) := box27924_6_gram9_rightRows.map Grid.ofRows
private theorem box27924_6_gram9_right_eq : splitChild? row27924Orientation.signs box27924_6_gram9_run0 0 0 3 7 (35435645785528) true = box27924_6_gram9_right := by decide +kernel

private def box27924_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram9_left.bind (run row27924Orientation.signs 9 0xb451a793b873b7535341b3979783b7534371))).map Grid.toRows)
private def box27924_6_gram10_run0 : Option (Grid 12) := box27924_6_gram10_run0Rows.map Grid.ofRows
private theorem box27924_6_gram10_run0_eq : (box27924_6_gram9_left.bind (run row27924Orientation.signs 9 0xb451a793b873b7535341b3979783b7534371)) = box27924_6_gram10_run0 := by decide +kernel

private theorem box27924_6_gram10_run : box27924_6_gram9_left.bind (run row27924Orientation.signs 9 0xb451a793b873b7535341b3979783b7534371) = box27924_6_gram10_run0 :=
  box27924_6_gram10_run0_eq

private def box27924_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram10_run0 0 0 1 7 (-123570598388536) false).map Grid.toRows)
private def box27924_6_gram10_left : Option (Grid 12) := box27924_6_gram10_leftRows.map Grid.ofRows
private theorem box27924_6_gram10_left_eq : splitChild? row27924Orientation.signs box27924_6_gram10_run0 0 0 1 7 (-123570598388536) false = box27924_6_gram10_left := by decide +kernel

private def box27924_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram10_run0 0 0 1 7 (-123570598388536) true).map Grid.toRows)
private def box27924_6_gram10_right : Option (Grid 12) := box27924_6_gram10_rightRows.map Grid.ofRows
private theorem box27924_6_gram10_right_eq : splitChild? row27924Orientation.signs box27924_6_gram10_run0 0 0 1 7 (-123570598388536) true = box27924_6_gram10_right := by decide +kernel

private def box27924_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram10_left.bind (run row27924Orientation.signs 30 0x321021a832b7a2b6b2a6ba84b873ba2121303210a2b6b2a6b273b753b453ba43ba81a2815341327021303210b175a3842173b4535471437132717031))).map Grid.toRows)
private def box27924_6_gram11_run0 : Option (Grid 12) := box27924_6_gram11_run0Rows.map Grid.ofRows
private theorem box27924_6_gram11_run0_eq : (box27924_6_gram10_left.bind (run row27924Orientation.signs 30 0x321021a832b7a2b6b2a6ba84b873ba2121303210a2b6b2a6b273b753b453ba43ba81a2815341327021303210b175a3842173b4535471437132717031)) = box27924_6_gram11_run0 := by decide +kernel

private theorem box27924_6_gram11_run : box27924_6_gram10_left.bind (run row27924Orientation.signs 30 0x321021a832b7a2b6b2a6ba84b873ba2121303210a2b6b2a6b273b753b453ba43ba81a2815341327021303210b175a3842173b4535471437132717031) = box27924_6_gram11_run0 :=
  box27924_6_gram11_run0_eq

def box27924_6_gram11 : Tree 12 := .close 30 0x321021a832b7a2b6b2a6ba84b873ba2121303210a2b6b2a6b273b753b453ba43ba81a2815341327021303210b175a3842173b4535471437132717031
private theorem box27924_6_gram11_checked : box27924_6_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27924_6_gram11_run (by decide +kernel)

private def box27924_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram10_right.bind (run row27924Orientation.signs 18 0x521021a8a2b6ba84b873b2735073b753ba43ba71b45153413270a384b173547143717031))).map Grid.toRows)
private def box27924_6_gram12_run0 : Option (Grid 12) := box27924_6_gram12_run0Rows.map Grid.ofRows
private theorem box27924_6_gram12_run0_eq : (box27924_6_gram10_right.bind (run row27924Orientation.signs 18 0x521021a8a2b6ba84b873b2735073b753ba43ba71b45153413270a384b173547143717031)) = box27924_6_gram12_run0 := by decide +kernel

private theorem box27924_6_gram12_run : box27924_6_gram10_right.bind (run row27924Orientation.signs 18 0x521021a8a2b6ba84b873b2735073b753ba43ba71b45153413270a384b173547143717031) = box27924_6_gram12_run0 :=
  box27924_6_gram12_run0_eq

def box27924_6_gram12 : Tree 12 := .close 18 0x521021a8a2b6ba84b873b2735073b753ba43ba71b45153413270a384b173547143717031
private theorem box27924_6_gram12_checked : box27924_6_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram12_run (by decide +kernel)

def box27924_6_gram10 : Tree 12 := .split 9 0xb451a793b873b7535341b3979783b7534371 1 7 (-123570598388536) box27924_6_gram11 box27924_6_gram12
private theorem box27924_6_gram10_checked : box27924_6_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box27924_6_gram10_run box27924_6_gram10_left_eq box27924_6_gram10_right_eq box27924_6_gram11_checked box27924_6_gram12_checked

private def box27924_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram9_right.bind (run row27924Orientation.signs 32 0x719391a2a192a28121303210a2b6b27392738273b753ba9021303210b397a0849173b07390738073b753403121303210b397978392832173b753437132717031))).map Grid.toRows)
private def box27924_6_gram13_run0 : Option (Grid 12) := box27924_6_gram13_run0Rows.map Grid.ofRows
private theorem box27924_6_gram13_run0_eq : (box27924_6_gram9_right.bind (run row27924Orientation.signs 32 0x719391a2a192a28121303210a2b6b27392738273b753ba9021303210b397a0849173b07390738073b753403121303210b397978392832173b753437132717031)) = box27924_6_gram13_run0 := by decide +kernel

private theorem box27924_6_gram13_run : box27924_6_gram9_right.bind (run row27924Orientation.signs 32 0x719391a2a192a28121303210a2b6b27392738273b753ba9021303210b397a0849173b07390738073b753403121303210b397978392832173b753437132717031) = box27924_6_gram13_run0 :=
  box27924_6_gram13_run0_eq

def box27924_6_gram13 : Tree 12 := .close 32 0x719391a2a192a28121303210a2b6b27392738273b753ba9021303210b397a0849173b07390738073b753403121303210b397978392832173b753437132717031
private theorem box27924_6_gram13_checked : box27924_6_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram13_run (by decide +kernel)

def box27924_6_gram9 : Tree 12 := .split 10 0x91b7b175b7535341321021734371437554715371 3 7 (35435645785528) box27924_6_gram10 box27924_6_gram13
private theorem box27924_6_gram9_checked : box27924_6_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_6_gram9_run box27924_6_gram9_left_eq box27924_6_gram9_right_eq box27924_6_gram10_checked box27924_6_gram13_checked

def box27924_6_gram5 : Tree 12 := .split 1 0xb753 1 7 (-133922175490561) box27924_6_gram6 box27924_6_gram9
private theorem box27924_6_gram5_checked : box27924_6_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_6_gram5_run box27924_6_gram5_left_eq box27924_6_gram5_right_eq box27924_6_gram6_checked box27924_6_gram9_checked

private def box27924_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram4_right.bind (run row27924Orientation.signs 32 0xa174a793a3b2a1b2ba62ba21a2b6b2a6b253ba62a281ba2153215287b2a68573b253ba2185215321ba90213032105287b2a6b2738273b073b753b152a28185215321ba9021303210b097b2738273b0739073b75353212130321021303210b175a084978321738073b75332717031))).map Grid.toRows)
private def box27924_6_gram14_run0 : Option (Grid 12) := box27924_6_gram14_run0Rows.map Grid.ofRows
private theorem box27924_6_gram14_run0_eq : (box27924_6_gram4_right.bind (run row27924Orientation.signs 32 0xa174a793a3b2a1b2ba62ba21a2b6b2a6b253ba62a281ba2153215287b2a68573b253ba2185215321ba90213032105287b2a6b2738273b073b753b152a28185215321ba9021303210b097b2738273b0739073b75353212130321021303210b175a084978321738073b75332717031)) = box27924_6_gram14_run0 := by decide +kernel

private def box27924_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram14_run0.bind (run row27924Orientation.signs 23 0xa174a793a3b2a1b2ba62ba21a2b6b2a6b253ba62a281ba2153215287b2a68573b253ba2185215321ba9021303210))).map Grid.toRows)
private def box27924_6_gram14_run32 : Option (Grid 12) := box27924_6_gram14_run32Rows.map Grid.ofRows
private theorem box27924_6_gram14_run32_eq : (box27924_6_gram14_run0.bind (run row27924Orientation.signs 23 0xa174a793a3b2a1b2ba62ba21a2b6b2a6b253ba62a281ba2153215287b2a68573b253ba2185215321ba9021303210)) = box27924_6_gram14_run32 := by decide +kernel

private theorem box27924_6_gram14_run : box27924_6_gram4_right.bind (run row27924Orientation.signs 55 0xa174a793a3b2a1b2ba62ba21a2b6b2a6b253ba62a281ba2153215287b2a68573b253ba2185215321ba90213032105287b2a6b2738273b073b753b152a28185215321ba9021303210b097b2738273b0739073b75353212130321021303210b175a084978321738073b75332717031) = box27924_6_gram14_run32 :=
  run_from_eq row27924Orientation.signs 32 23 0xa174a793a3b2a1b2ba62ba21a2b6b2a6b253ba62a281ba2153215287b2a68573b253ba2185215321ba90213032105287b2a6b2738273b073b753b152a28185215321ba9021303210b097b2738273b0739073b75353212130321021303210b175a084978321738073b75332717031 box27924_6_gram14_run0_eq (box27924_6_gram14_run32_eq)

def box27924_6_gram14 : Tree 12 := .close 55 0xa174a793a3b2a1b2ba62ba21a2b6b2a6b253ba62a281ba2153215287b2a68573b253ba2185215321ba90213032105287b2a6b2738273b073b753b152a28185215321ba9021303210b097b2738273b0739073b75353212130321021303210b175a084978321738073b75332717031
private theorem box27924_6_gram14_checked : box27924_6_gram14.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram14_run (by decide +kernel)

def box27924_6_gram4 : Tree 12 := .split 2 0x85415471 3 7 (50807183485078) box27924_6_gram5 box27924_6_gram14
private theorem box27924_6_gram4_checked : box27924_6_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_6_gram4_run box27924_6_gram4_left_eq box27924_6_gram4_right_eq box27924_6_gram5_checked box27924_6_gram14_checked

def box27924_6_gram2 : Tree 12 := .split 0 0x0 1 7 (-154625329694611) box27924_6_gram3 box27924_6_gram4
private theorem box27924_6_gram2_checked : box27924_6_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_6_gram2_run box27924_6_gram2_left_eq box27924_6_gram2_right_eq box27924_6_gram3_checked box27924_6_gram4_checked

private def box27924_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27924_6_gram15_run0 : Option (Grid 12) := box27924_6_gram15_run0Rows.map Grid.ofRows
private theorem box27924_6_gram15_run0_eq : (box27924_6_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271)) = box27924_6_gram15_run0 := by decide +kernel

private theorem box27924_6_gram15_run : box27924_6_gram1_right.bind (run row27924Orientation.signs 3 0x321021733271) = box27924_6_gram15_run0 :=
  box27924_6_gram15_run0_eq

def box27924_6_gram15 : Tree 12 := .close 3 0x321021733271
private theorem box27924_6_gram15_checked : box27924_6_gram15.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram15_run (by decide +kernel)

def box27924_6_gram1 : Tree 12 := .split 3 0x321021308271 3 7 (81550258884179) box27924_6_gram2 box27924_6_gram15
theorem box27924_6_gram1_checked : box27924_6_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_6_gram1_run box27924_6_gram1_left_eq box27924_6_gram1_right_eq box27924_6_gram2_checked box27924_6_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

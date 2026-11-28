module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram128_right.bind (run row27686Orientation.signs 5 0x437575a154a1a451a351))).map Grid.toRows)
private def box27686_12_gram180_run0 : Option (Grid 12) := box27686_12_gram180_run0Rows.map Grid.ofRows
private theorem box27686_12_gram180_run0_eq : (box27686_12_gram128_right.bind (run row27686Orientation.signs 5 0x437575a154a1a451a351)) = box27686_12_gram180_run0 := by decide +kernel

private theorem box27686_12_gram180_run : box27686_12_gram128_right.bind (run row27686Orientation.signs 5 0x437575a154a1a451a351) = box27686_12_gram180_run0 :=
  box27686_12_gram180_run0_eq

private def box27686_12_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram180_run0 0 0 3 7 (-9700476232996) false).map Grid.toRows)
private def box27686_12_gram180_left : Option (Grid 12) := box27686_12_gram180_leftRows.map Grid.ofRows
private theorem box27686_12_gram180_left_eq : splitChild? row27686Orientation.signs box27686_12_gram180_run0 0 0 3 7 (-9700476232996) false = box27686_12_gram180_left := by decide +kernel

private def box27686_12_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram180_run0 0 0 3 7 (-9700476232996) true).map Grid.toRows)
private def box27686_12_gram180_right : Option (Grid 12) := box27686_12_gram180_rightRows.map Grid.ofRows
private theorem box27686_12_gram180_right_eq : splitChild? row27686Orientation.signs box27686_12_gram180_run0 0 0 3 7 (-9700476232996) true = box27686_12_gram180_right := by decide +kernel

private def box27686_12_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram180_left.bind (run row27686Orientation.signs 4 0x9541547187a375a3))).map Grid.toRows)
private def box27686_12_gram181_run0 : Option (Grid 12) := box27686_12_gram181_run0Rows.map Grid.ofRows
private theorem box27686_12_gram181_run0_eq : (box27686_12_gram180_left.bind (run row27686Orientation.signs 4 0x9541547187a375a3)) = box27686_12_gram181_run0 := by decide +kernel

private theorem box27686_12_gram181_run : box27686_12_gram180_left.bind (run row27686Orientation.signs 4 0x9541547187a375a3) = box27686_12_gram181_run0 :=
  box27686_12_gram181_run0_eq

private def box27686_12_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram181_run0 0 0 1 7 (-136392300865727) false).map Grid.toRows)
private def box27686_12_gram181_left : Option (Grid 12) := box27686_12_gram181_leftRows.map Grid.ofRows
private theorem box27686_12_gram181_left_eq : splitChild? row27686Orientation.signs box27686_12_gram181_run0 0 0 1 7 (-136392300865727) false = box27686_12_gram181_left := by decide +kernel

private def box27686_12_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram181_run0 0 0 1 7 (-136392300865727) true).map Grid.toRows)
private def box27686_12_gram181_right : Option (Grid 12) := box27686_12_gram181_rightRows.map Grid.ofRows
private theorem box27686_12_gram181_right_eq : splitChild? row27686Orientation.signs box27686_12_gram181_run0 0 0 1 7 (-136392300865727) true = box27686_12_gram181_right := by decide +kernel

private def box27686_12_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram181_left.bind (run row27686Orientation.signs 22 0x87938493907380919870974080a3879391739073a04140319870a9409740a97480a3a073a471437197417031))).map Grid.toRows)
private def box27686_12_gram182_run0 : Option (Grid 12) := box27686_12_gram182_run0Rows.map Grid.ofRows
private theorem box27686_12_gram182_run0_eq : (box27686_12_gram181_left.bind (run row27686Orientation.signs 22 0x87938493907380919870974080a3879391739073a04140319870a9409740a97480a3a073a471437197417031)) = box27686_12_gram182_run0 := by decide +kernel

private theorem box27686_12_gram182_run : box27686_12_gram181_left.bind (run row27686Orientation.signs 22 0x87938493907380919870974080a3879391739073a04140319870a9409740a97480a3a073a471437197417031) = box27686_12_gram182_run0 :=
  box27686_12_gram182_run0_eq

private def box27686_12_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram182_run0 0 0 1 10 (182923577977626) false).map Grid.toRows)
private def box27686_12_gram182_left : Option (Grid 12) := box27686_12_gram182_leftRows.map Grid.ofRows
private theorem box27686_12_gram182_left_eq : splitChild? row27686Orientation.signs box27686_12_gram182_run0 0 0 1 10 (182923577977626) false = box27686_12_gram182_left := by decide +kernel

private def box27686_12_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram182_run0 0 0 1 10 (182923577977626) true).map Grid.toRows)
private def box27686_12_gram182_right : Option (Grid 12) := box27686_12_gram182_rightRows.map Grid.ofRows
private theorem box27686_12_gram182_right_eq : splitChild? row27686Orientation.signs box27686_12_gram182_run0 0 0 1 10 (182923577977626) true = box27686_12_gram182_right := by decide +kernel

private def box27686_12_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram182_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341984084a787a3a471a451a341))).map Grid.toRows)
private def box27686_12_gram183_run0 : Option (Grid 12) := box27686_12_gram183_run0Rows.map Grid.ofRows
private theorem box27686_12_gram183_run0_eq : (box27686_12_gram182_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341984084a787a3a471a451a341)) = box27686_12_gram183_run0 := by decide +kernel

private theorem box27686_12_gram183_run : box27686_12_gram182_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341984084a787a3a471a451a341) = box27686_12_gram183_run0 :=
  box27686_12_gram183_run0_eq

private def box27686_12_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram183_run0 0 0 3 7 (-21694348053361) false).map Grid.toRows)
private def box27686_12_gram183_left : Option (Grid 12) := box27686_12_gram183_leftRows.map Grid.ofRows
private theorem box27686_12_gram183_left_eq : splitChild? row27686Orientation.signs box27686_12_gram183_run0 0 0 3 7 (-21694348053361) false = box27686_12_gram183_left := by decide +kernel

private def box27686_12_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram183_run0 0 0 3 7 (-21694348053361) true).map Grid.toRows)
private def box27686_12_gram183_right : Option (Grid 12) := box27686_12_gram183_rightRows.map Grid.ofRows
private theorem box27686_12_gram183_right_eq : splitChild? row27686Orientation.signs box27686_12_gram183_run0 0 0 3 7 (-21694348053361) true = box27686_12_gram183_right := by decide +kernel

private def box27686_12_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram183_left.bind (run row27686Orientation.signs 10 0x73a9a9b8a9739873ba81b19887a3b19398739173))).map Grid.toRows)
private def box27686_12_gram184_run0 : Option (Grid 12) := box27686_12_gram184_run0Rows.map Grid.ofRows
private theorem box27686_12_gram184_run0_eq : (box27686_12_gram183_left.bind (run row27686Orientation.signs 10 0x73a9a9b8a9739873ba81b19887a3b19398739173)) = box27686_12_gram184_run0 := by decide +kernel

private theorem box27686_12_gram184_run : box27686_12_gram183_left.bind (run row27686Orientation.signs 10 0x73a9a9b8a9739873ba81b19887a3b19398739173) = box27686_12_gram184_run0 :=
  box27686_12_gram184_run0_eq

def box27686_12_gram184 : Tree 12 := .close 10 0x73a9a9b8a9739873ba81b19887a3b19398739173
private theorem box27686_12_gram184_checked : box27686_12_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram183_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram184_run (by decide +kernel)

private def box27686_12_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram183_right.bind (run row27686Orientation.signs 12 0x73a9a9b8a9739873ba819740b19887a3b193987391737031))).map Grid.toRows)
private def box27686_12_gram185_run0 : Option (Grid 12) := box27686_12_gram185_run0Rows.map Grid.ofRows
private theorem box27686_12_gram185_run0_eq : (box27686_12_gram183_right.bind (run row27686Orientation.signs 12 0x73a9a9b8a9739873ba819740b19887a3b193987391737031)) = box27686_12_gram185_run0 := by decide +kernel

private theorem box27686_12_gram185_run : box27686_12_gram183_right.bind (run row27686Orientation.signs 12 0x73a9a9b8a9739873ba819740b19887a3b193987391737031) = box27686_12_gram185_run0 :=
  box27686_12_gram185_run0_eq

def box27686_12_gram185 : Tree 12 := .close 12 0x73a9a9b8a9739873ba819740b19887a3b193987391737031
private theorem box27686_12_gram185_checked : box27686_12_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram183_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram185_run (by decide +kernel)

def box27686_12_gram183 : Tree 12 := .split 10 0xb398987387a3a341984084a787a3a471a451a341 3 7 (-21694348053361) box27686_12_gram184 box27686_12_gram185
private theorem box27686_12_gram183_checked : box27686_12_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram182_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram183_run box27686_12_gram183_left_eq box27686_12_gram183_right_eq box27686_12_gram184_checked box27686_12_gram185_checked

private def box27686_12_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram182_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_12_gram186_run0 : Option (Grid 12) := box27686_12_gram186_run0Rows.map Grid.ofRows
private theorem box27686_12_gram186_run0_eq : (box27686_12_gram182_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_12_gram186_run0 := by decide +kernel

private theorem box27686_12_gram186_run : box27686_12_gram182_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_12_gram186_run0 :=
  box27686_12_gram186_run0_eq

def box27686_12_gram186 : Tree 12 := .close 1 0xa031
private theorem box27686_12_gram186_checked : box27686_12_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram182_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram186_run (by decide +kernel)

def box27686_12_gram182 : Tree 12 := .split 22 0x87938493907380919870974080a3879391739073a04140319870a9409740a97480a3a073a471437197417031 1 10 (182923577977626) box27686_12_gram183 box27686_12_gram186
private theorem box27686_12_gram182_checked : box27686_12_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram181_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram182_run box27686_12_gram182_left_eq box27686_12_gram182_right_eq box27686_12_gram183_checked box27686_12_gram186_checked

private def box27686_12_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram181_right.bind (run row27686Orientation.signs 15 0x879384939871974091404031a940a073a95395439143a471437197417031))).map Grid.toRows)
private def box27686_12_gram187_run0 : Option (Grid 12) := box27686_12_gram187_run0Rows.map Grid.ofRows
private theorem box27686_12_gram187_run0_eq : (box27686_12_gram181_right.bind (run row27686Orientation.signs 15 0x879384939871974091404031a940a073a95395439143a471437197417031)) = box27686_12_gram187_run0 := by decide +kernel

private theorem box27686_12_gram187_run : box27686_12_gram181_right.bind (run row27686Orientation.signs 15 0x879384939871974091404031a940a073a95395439143a471437197417031) = box27686_12_gram187_run0 :=
  box27686_12_gram187_run0_eq

private def box27686_12_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram187_run0 0 0 1 10 (180696817783259) false).map Grid.toRows)
private def box27686_12_gram187_left : Option (Grid 12) := box27686_12_gram187_leftRows.map Grid.ofRows
private theorem box27686_12_gram187_left_eq : splitChild? row27686Orientation.signs box27686_12_gram187_run0 0 0 1 10 (180696817783259) false = box27686_12_gram187_left := by decide +kernel

private def box27686_12_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram187_run0 0 0 1 10 (180696817783259) true).map Grid.toRows)
private def box27686_12_gram187_right : Option (Grid 12) := box27686_12_gram187_rightRows.map Grid.ofRows
private theorem box27686_12_gram187_right_eq : splitChild? row27686Orientation.signs box27686_12_gram187_run0 0 0 1 10 (180696817783259) true = box27686_12_gram187_right := by decide +kernel

private def box27686_12_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram187_left.bind (run row27686Orientation.signs 10 0x984087a380a38471a341a04187a375a1a471a341))).map Grid.toRows)
private def box27686_12_gram188_run0 : Option (Grid 12) := box27686_12_gram188_run0Rows.map Grid.ofRows
private theorem box27686_12_gram188_run0_eq : (box27686_12_gram187_left.bind (run row27686Orientation.signs 10 0x984087a380a38471a341a04187a375a1a471a341)) = box27686_12_gram188_run0 := by decide +kernel

private theorem box27686_12_gram188_run : box27686_12_gram187_left.bind (run row27686Orientation.signs 10 0x984087a380a38471a341a04187a375a1a471a341) = box27686_12_gram188_run0 :=
  box27686_12_gram188_run0_eq

private def box27686_12_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram188_run0 0 0 3 7 (-21694348053361) false).map Grid.toRows)
private def box27686_12_gram188_left : Option (Grid 12) := box27686_12_gram188_leftRows.map Grid.ofRows
private theorem box27686_12_gram188_left_eq : splitChild? row27686Orientation.signs box27686_12_gram188_run0 0 0 3 7 (-21694348053361) false = box27686_12_gram188_left := by decide +kernel

private def box27686_12_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram188_run0 0 0 3 7 (-21694348053361) true).map Grid.toRows)
private def box27686_12_gram188_right : Option (Grid 12) := box27686_12_gram188_rightRows.map Grid.ofRows
private theorem box27686_12_gram188_right_eq : splitChild? row27686Orientation.signs box27686_12_gram188_run0 0 0 3 7 (-21694348053361) true = box27686_12_gram188_right := by decide +kernel

private def box27686_12_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram188_left.bind (run row27686Orientation.signs 31 0xa17575b3b793b753b3a9a9b8b7a8b375b783a973b573ba81b7819740b398b198b7948793b19397839873917340319740b39887a375a39873a37143717031))).map Grid.toRows)
private def box27686_12_gram189_run0 : Option (Grid 12) := box27686_12_gram189_run0Rows.map Grid.ofRows
private theorem box27686_12_gram189_run0_eq : (box27686_12_gram188_left.bind (run row27686Orientation.signs 31 0xa17575b3b793b753b3a9a9b8b7a8b375b783a973b573ba81b7819740b398b198b7948793b19397839873917340319740b39887a375a39873a37143717031)) = box27686_12_gram189_run0 := by decide +kernel

private theorem box27686_12_gram189_run : box27686_12_gram188_left.bind (run row27686Orientation.signs 31 0xa17575b3b793b753b3a9a9b8b7a8b375b783a973b573ba81b7819740b398b198b7948793b19397839873917340319740b39887a375a39873a37143717031) = box27686_12_gram189_run0 :=
  box27686_12_gram189_run0_eq

def box27686_12_gram189 : Tree 12 := .close 31 0xa17575b3b793b753b3a9a9b8b7a8b375b783a973b573ba81b7819740b398b198b7948793b19397839873917340319740b39887a375a39873a37143717031
private theorem box27686_12_gram189_checked : box27686_12_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram188_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram189_run (by decide +kernel)

private def box27686_12_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram188_right.bind (run row27686Orientation.signs 32 0xb7535372b7323270b39752b6b375b265709497a3b573b273b781a341a490b3a9a9b8b7a8b1988793a973987391738173ba819740b1988793b1939873527391738173907332709740b39887a387939783987390737031))).map Grid.toRows)
private def box27686_12_gram190_run0 : Option (Grid 12) := box27686_12_gram190_run0Rows.map Grid.ofRows
private theorem box27686_12_gram190_run0_eq : (box27686_12_gram188_right.bind (run row27686Orientation.signs 32 0xb7535372b7323270b39752b6b375b265709497a3b573b273b781a341a490b3a9a9b8b7a8b1988793a973987391738173ba819740b1988793b1939873527391738173907332709740b39887a387939783987390737031)) = box27686_12_gram190_run0 := by decide +kernel

private def box27686_12_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram190_run0.bind (run row27686Orientation.signs 11 0xb7535372b7323270b39752b6b375b265709497a3b573))).map Grid.toRows)
private def box27686_12_gram190_run32 : Option (Grid 12) := box27686_12_gram190_run32Rows.map Grid.ofRows
private theorem box27686_12_gram190_run32_eq : (box27686_12_gram190_run0.bind (run row27686Orientation.signs 11 0xb7535372b7323270b39752b6b375b265709497a3b573)) = box27686_12_gram190_run32 := by decide +kernel

private theorem box27686_12_gram190_run : box27686_12_gram188_right.bind (run row27686Orientation.signs 43 0xb7535372b7323270b39752b6b375b265709497a3b573b273b781a341a490b3a9a9b8b7a8b1988793a973987391738173ba819740b1988793b1939873527391738173907332709740b39887a387939783987390737031) = box27686_12_gram190_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb7535372b7323270b39752b6b375b265709497a3b573b273b781a341a490b3a9a9b8b7a8b1988793a973987391738173ba819740b1988793b1939873527391738173907332709740b39887a387939783987390737031 box27686_12_gram190_run0_eq (box27686_12_gram190_run32_eq)

def box27686_12_gram190 : Tree 12 := .close 43 0xb7535372b7323270b39752b6b375b265709497a3b573b273b781a341a490b3a9a9b8b7a8b1988793a973987391738173ba819740b1988793b1939873527391738173907332709740b39887a387939783987390737031
private theorem box27686_12_gram190_checked : box27686_12_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram188_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram190_run (by decide +kernel)

def box27686_12_gram188 : Tree 12 := .split 10 0x984087a380a38471a341a04187a375a1a471a341 3 7 (-21694348053361) box27686_12_gram189 box27686_12_gram190
private theorem box27686_12_gram188_checked : box27686_12_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram187_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram188_run box27686_12_gram188_left_eq box27686_12_gram188_right_eq box27686_12_gram189_checked box27686_12_gram190_checked

private def box27686_12_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram187_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_12_gram191_run0 : Option (Grid 12) := box27686_12_gram191_run0Rows.map Grid.ofRows
private theorem box27686_12_gram191_run0_eq : (box27686_12_gram187_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_12_gram191_run0 := by decide +kernel

private theorem box27686_12_gram191_run : box27686_12_gram187_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_12_gram191_run0 :=
  box27686_12_gram191_run0_eq

def box27686_12_gram191 : Tree 12 := .close 1 0xa031
private theorem box27686_12_gram191_checked : box27686_12_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram187_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram191_run (by decide +kernel)

def box27686_12_gram187 : Tree 12 := .split 15 0x879384939871974091404031a940a073a95395439143a471437197417031 1 10 (180696817783259) box27686_12_gram188 box27686_12_gram191
private theorem box27686_12_gram187_checked : box27686_12_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram181_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram187_run box27686_12_gram187_left_eq box27686_12_gram187_right_eq box27686_12_gram188_checked box27686_12_gram191_checked

def box27686_12_gram181 : Tree 12 := .split 4 0x9541547187a375a3 1 7 (-136392300865727) box27686_12_gram182 box27686_12_gram187
private theorem box27686_12_gram181_checked : box27686_12_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram180_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram181_run box27686_12_gram181_left_eq box27686_12_gram181_right_eq box27686_12_gram182_checked box27686_12_gram187_checked

private def box27686_12_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram180_right.bind (run row27686Orientation.signs 2 0x87a375a3))).map Grid.toRows)
private def box27686_12_gram192_run0 : Option (Grid 12) := box27686_12_gram192_run0Rows.map Grid.ofRows
private theorem box27686_12_gram192_run0_eq : (box27686_12_gram180_right.bind (run row27686Orientation.signs 2 0x87a375a3)) = box27686_12_gram192_run0 := by decide +kernel

private theorem box27686_12_gram192_run : box27686_12_gram180_right.bind (run row27686Orientation.signs 2 0x87a375a3) = box27686_12_gram192_run0 :=
  box27686_12_gram192_run0_eq

private def box27686_12_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram192_run0 0 0 1 7 (-136392300865727) false).map Grid.toRows)
private def box27686_12_gram192_left : Option (Grid 12) := box27686_12_gram192_leftRows.map Grid.ofRows
private theorem box27686_12_gram192_left_eq : splitChild? row27686Orientation.signs box27686_12_gram192_run0 0 0 1 7 (-136392300865727) false = box27686_12_gram192_left := by decide +kernel

private def box27686_12_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram192_run0 0 0 1 7 (-136392300865727) true).map Grid.toRows)
private def box27686_12_gram192_right : Option (Grid 12) := box27686_12_gram192_rightRows.map Grid.ofRows
private theorem box27686_12_gram192_right_eq : splitChild? row27686Orientation.signs box27686_12_gram192_run0 0 0 1 7 (-136392300865727) true = box27686_12_gram192_right := by decide +kernel

private def box27686_12_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram192_left.bind (run row27686Orientation.signs 32 0x53b7b597b397b795b78587a375a3b793b783b57385738753a35185b995b8b7a8b398b37587a3ba83b7839873b573957353717351974095b8b7a8b39885a7705487a375a3ba839873b5738573a3517031b7a8b39887a38793b783987353717351974087a375a38793a35153714031984084a7a475437587a375a380a3879384939073a451a351987097404375a175a0738073507354715371974175317031))).map Grid.toRows)
private def box27686_12_gram193_run0 : Option (Grid 12) := box27686_12_gram193_run0Rows.map Grid.ofRows
private theorem box27686_12_gram193_run0_eq : (box27686_12_gram192_left.bind (run row27686Orientation.signs 32 0x53b7b597b397b795b78587a375a3b793b783b57385738753a35185b995b8b7a8b398b37587a3ba83b7839873b573957353717351974095b8b7a8b39885a7705487a375a3ba839873b5738573a3517031b7a8b39887a38793b783987353717351974087a375a38793a35153714031984084a7a475437587a375a380a3879384939073a451a351987097404375a175a0738073507354715371974175317031)) = box27686_12_gram193_run0 := by decide +kernel

private def box27686_12_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram193_run0.bind (run row27686Orientation.signs 32 0x53b7b597b397b795b78587a375a3b793b783b57385738753a35185b995b8b7a8b398b37587a3ba83b7839873b573957353717351974095b8b7a8b39885a7705487a375a3ba839873b5738573a3517031b7a8b39887a38793b78398735371))).map Grid.toRows)
private def box27686_12_gram193_run32 : Option (Grid 12) := box27686_12_gram193_run32Rows.map Grid.ofRows
private theorem box27686_12_gram193_run32_eq : (box27686_12_gram193_run0.bind (run row27686Orientation.signs 32 0x53b7b597b397b795b78587a375a3b793b783b57385738753a35185b995b8b7a8b398b37587a3ba83b7839873b573957353717351974095b8b7a8b39885a7705487a375a3ba839873b5738573a3517031b7a8b39887a38793b78398735371)) = box27686_12_gram193_run32 := by decide +kernel

private def box27686_12_gram193_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram193_run32.bind (run row27686Orientation.signs 15 0x53b7b597b397b795b78587a375a3b793b783b57385738753a35185b995b8))).map Grid.toRows)
private def box27686_12_gram193_run64 : Option (Grid 12) := box27686_12_gram193_run64Rows.map Grid.ofRows
private theorem box27686_12_gram193_run64_eq : (box27686_12_gram193_run32.bind (run row27686Orientation.signs 15 0x53b7b597b397b795b78587a375a3b793b783b57385738753a35185b995b8)) = box27686_12_gram193_run64 := by decide +kernel

private theorem box27686_12_gram193_run : box27686_12_gram192_left.bind (run row27686Orientation.signs 79 0x53b7b597b397b795b78587a375a3b793b783b57385738753a35185b995b8b7a8b398b37587a3ba83b7839873b573957353717351974095b8b7a8b39885a7705487a375a3ba839873b5738573a3517031b7a8b39887a38793b783987353717351974087a375a38793a35153714031984084a7a475437587a375a380a3879384939073a451a351987097404375a175a0738073507354715371974175317031) = box27686_12_gram193_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x53b7b597b397b795b78587a375a3b793b783b57385738753a35185b995b8b7a8b398b37587a3ba83b7839873b573957353717351974095b8b7a8b39885a7705487a375a3ba839873b5738573a3517031b7a8b39887a38793b783987353717351974087a375a38793a35153714031984084a7a475437587a375a380a3879384939073a451a351987097404375a175a0738073507354715371974175317031 box27686_12_gram193_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x53b7b597b397b795b78587a375a3b793b783b57385738753a35185b995b8b7a8b398b37587a3ba83b7839873b573957353717351974095b8b7a8b39885a7705487a375a3ba839873b5738573a3517031b7a8b39887a38793b78398735371 box27686_12_gram193_run32_eq (box27686_12_gram193_run64_eq))

def box27686_12_gram193 : Tree 12 := .close 79 0x53b7b597b397b795b78587a375a3b793b783b57385738753a35185b995b8b7a8b398b37587a3ba83b7839873b573957353717351974095b8b7a8b39885a7705487a375a3ba839873b5738573a3517031b7a8b39887a38793b783987353717351974087a375a38793a35153714031984084a7a475437587a375a380a3879384939073a451a351987097404375a175a0738073507354715371974175317031
private theorem box27686_12_gram193_checked : box27686_12_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram192_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram193_run (by decide +kernel)

private def box27686_12_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram192_right.bind (run row27686Orientation.signs 8 0x97409741a93140315073914343717031))).map Grid.toRows)
private def box27686_12_gram194_run0 : Option (Grid 12) := box27686_12_gram194_run0Rows.map Grid.ofRows
private theorem box27686_12_gram194_run0_eq : (box27686_12_gram192_right.bind (run row27686Orientation.signs 8 0x97409741a93140315073914343717031)) = box27686_12_gram194_run0 := by decide +kernel

private theorem box27686_12_gram194_run : box27686_12_gram192_right.bind (run row27686Orientation.signs 8 0x97409741a93140315073914343717031) = box27686_12_gram194_run0 :=
  box27686_12_gram194_run0_eq

private def box27686_12_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram194_run0 0 0 1 10 (181610267990391) false).map Grid.toRows)
private def box27686_12_gram194_left : Option (Grid 12) := box27686_12_gram194_leftRows.map Grid.ofRows
private theorem box27686_12_gram194_left_eq : splitChild? row27686Orientation.signs box27686_12_gram194_run0 0 0 1 10 (181610267990391) false = box27686_12_gram194_left := by decide +kernel

private def box27686_12_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram194_run0 0 0 1 10 (181610267990391) true).map Grid.toRows)
private def box27686_12_gram194_right : Option (Grid 12) := box27686_12_gram194_rightRows.map Grid.ofRows
private theorem box27686_12_gram194_right_eq : splitChild? row27686Orientation.signs box27686_12_gram194_run0 0 0 1 10 (181610267990391) true = box27686_12_gram194_right := by decide +kernel

private def box27686_12_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram194_left.bind (run row27686Orientation.signs 7 0x98a3a94080a3a341a041a471a051))).map Grid.toRows)
private def box27686_12_gram195_run0 : Option (Grid 12) := box27686_12_gram195_run0Rows.map Grid.ofRows
private theorem box27686_12_gram195_run0_eq : (box27686_12_gram194_left.bind (run row27686Orientation.signs 7 0x98a3a94080a3a341a041a471a051)) = box27686_12_gram195_run0 := by decide +kernel

private theorem box27686_12_gram195_run : box27686_12_gram194_left.bind (run row27686Orientation.signs 7 0x98a3a94080a3a341a041a471a051) = box27686_12_gram195_run0 :=
  box27686_12_gram195_run0_eq

private def box27686_12_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram195_run0 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram195_left : Option (Grid 12) := box27686_12_gram195_leftRows.map Grid.ofRows
private theorem box27686_12_gram195_left_eq : splitChild? row27686Orientation.signs box27686_12_gram195_run0 0 0 3 7 (2293395587369) false = box27686_12_gram195_left := by decide +kernel

private def box27686_12_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram195_run0 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram195_right : Option (Grid 12) := box27686_12_gram195_rightRows.map Grid.ofRows
private theorem box27686_12_gram195_right_eq : splitChild? row27686Orientation.signs box27686_12_gram195_run0 0 0 3 7 (2293395587369) true = box27686_12_gram195_right := by decide +kernel

private def box27686_12_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram195_left.bind (run row27686Orientation.signs 23 0xb193b398879398739840974084a787a387938493917390738073a34140319840974084a787a38793849343717031))).map Grid.toRows)
private def box27686_12_gram196_run0 : Option (Grid 12) := box27686_12_gram196_run0Rows.map Grid.ofRows
private theorem box27686_12_gram196_run0_eq : (box27686_12_gram195_left.bind (run row27686Orientation.signs 23 0xb193b398879398739840974084a787a387938493917390738073a34140319840974084a787a38793849343717031)) = box27686_12_gram196_run0 := by decide +kernel

private theorem box27686_12_gram196_run : box27686_12_gram195_left.bind (run row27686Orientation.signs 23 0xb193b398879398739840974084a787a387938493917390738073a34140319840974084a787a38793849343717031) = box27686_12_gram196_run0 :=
  box27686_12_gram196_run0_eq

private def box27686_12_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram196_run0 0 0 1 7 (-124759481587752) false).map Grid.toRows)
private def box27686_12_gram196_left : Option (Grid 12) := box27686_12_gram196_leftRows.map Grid.ofRows
private theorem box27686_12_gram196_left_eq : splitChild? row27686Orientation.signs box27686_12_gram196_run0 0 0 1 7 (-124759481587752) false = box27686_12_gram196_left := by decide +kernel

private def box27686_12_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram196_run0 0 0 1 7 (-124759481587752) true).map Grid.toRows)
private def box27686_12_gram196_right : Option (Grid 12) := box27686_12_gram196_rightRows.map Grid.ofRows
private theorem box27686_12_gram196_right_eq : splitChild? row27686Orientation.signs box27686_12_gram196_run0 0 0 1 7 (-124759481587752) true = box27686_12_gram196_right := by decide +kernel

private def box27686_12_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram196_left.bind (run row27686Orientation.signs 29 0x70527532503153b7b39752b6b265b7a3b2a3b5735273ba81b781b7a8b398b19875a387939873a2739173ba813270974087a381739073a3717031))).map Grid.toRows)
private def box27686_12_gram197_run0 : Option (Grid 12) := box27686_12_gram197_run0Rows.map Grid.ofRows
private theorem box27686_12_gram197_run0_eq : (box27686_12_gram196_left.bind (run row27686Orientation.signs 29 0x70527532503153b7b39752b6b265b7a3b2a3b5735273ba81b781b7a8b398b19875a387939873a2739173ba813270974087a381739073a3717031)) = box27686_12_gram197_run0 := by decide +kernel

private theorem box27686_12_gram197_run : box27686_12_gram196_left.bind (run row27686Orientation.signs 29 0x70527532503153b7b39752b6b265b7a3b2a3b5735273ba81b781b7a8b398b19875a387939873a2739173ba813270974087a381739073a3717031) = box27686_12_gram197_run0 :=
  box27686_12_gram197_run0_eq

def box27686_12_gram197 : Tree 12 := .close 29 0x70527532503153b7b39752b6b265b7a3b2a3b5735273ba81b781b7a8b398b19875a387939873a2739173ba813270974087a381739073a3717031
private theorem box27686_12_gram197_checked : box27686_12_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram196_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram197_run (by decide +kernel)

private def box27686_12_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram196_right.bind (run row27686Orientation.signs 21 0x52b6b265b2a3b5735273ba81b781b7a8b398b1989873a273ba813270974087a375a3b1939173a3717031))).map Grid.toRows)
private def box27686_12_gram198_run0 : Option (Grid 12) := box27686_12_gram198_run0Rows.map Grid.ofRows
private theorem box27686_12_gram198_run0_eq : (box27686_12_gram196_right.bind (run row27686Orientation.signs 21 0x52b6b265b2a3b5735273ba81b781b7a8b398b1989873a273ba813270974087a375a3b1939173a3717031)) = box27686_12_gram198_run0 := by decide +kernel

private theorem box27686_12_gram198_run : box27686_12_gram196_right.bind (run row27686Orientation.signs 21 0x52b6b265b2a3b5735273ba81b781b7a8b398b1989873a273ba813270974087a375a3b1939173a3717031) = box27686_12_gram198_run0 :=
  box27686_12_gram198_run0_eq

def box27686_12_gram198 : Tree 12 := .close 21 0x52b6b265b2a3b5735273ba81b781b7a8b398b1989873a273ba813270974087a375a3b1939173a3717031
private theorem box27686_12_gram198_checked : box27686_12_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram196_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram198_run (by decide +kernel)

def box27686_12_gram196 : Tree 12 := .split 23 0xb193b398879398739840974084a787a387938493917390738073a34140319840974084a787a38793849343717031 1 7 (-124759481587752) box27686_12_gram197 box27686_12_gram198
private theorem box27686_12_gram196_checked : box27686_12_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram195_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram196_run box27686_12_gram196_left_eq box27686_12_gram196_right_eq box27686_12_gram197_checked box27686_12_gram198_checked

private def box27686_12_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram195_right.bind (run row27686Orientation.signs 14 0x984084a78793849380739840974084a787a387938493907380737031))).map Grid.toRows)
private def box27686_12_gram199_run0 : Option (Grid 12) := box27686_12_gram199_run0Rows.map Grid.ofRows
private theorem box27686_12_gram199_run0_eq : (box27686_12_gram195_right.bind (run row27686Orientation.signs 14 0x984084a78793849380739840974084a787a387938493907380737031)) = box27686_12_gram199_run0 := by decide +kernel

private theorem box27686_12_gram199_run : box27686_12_gram195_right.bind (run row27686Orientation.signs 14 0x984084a78793849380739840974084a787a387938493907380737031) = box27686_12_gram199_run0 :=
  box27686_12_gram199_run0_eq

private def box27686_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram199_run0 0 0 1 7 (-124759481587752) false).map Grid.toRows)
private def box27686_12_gram199_left : Option (Grid 12) := box27686_12_gram199_leftRows.map Grid.ofRows
private theorem box27686_12_gram199_left_eq : splitChild? row27686Orientation.signs box27686_12_gram199_run0 0 0 1 7 (-124759481587752) false = box27686_12_gram199_left := by decide +kernel

private def box27686_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram199_run0 0 0 1 7 (-124759481587752) true).map Grid.toRows)
private def box27686_12_gram199_right : Option (Grid 12) := box27686_12_gram199_rightRows.map Grid.ofRows
private theorem box27686_12_gram199_right_eq : splitChild? row27686Orientation.signs box27686_12_gram199_run0 0 0 1 7 (-124759481587752) true = box27686_12_gram199_right := by decide +kernel

private def box27686_12_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram199_left.bind (run row27686Orientation.signs 30 0x85b995b89873b573957385735371974095b8b39885a787a375a387939873b5738573a35140319740b7a8b39875a38793b78398735371437175317031))).map Grid.toRows)
private def box27686_12_gram200_run0 : Option (Grid 12) := box27686_12_gram200_run0Rows.map Grid.ofRows
private theorem box27686_12_gram200_run0_eq : (box27686_12_gram199_left.bind (run row27686Orientation.signs 30 0x85b995b89873b573957385735371974095b8b39885a787a375a387939873b5738573a35140319740b7a8b39875a38793b78398735371437175317031)) = box27686_12_gram200_run0 := by decide +kernel

private theorem box27686_12_gram200_run : box27686_12_gram199_left.bind (run row27686Orientation.signs 30 0x85b995b89873b573957385735371974095b8b39885a787a375a387939873b5738573a35140319740b7a8b39875a38793b78398735371437175317031) = box27686_12_gram200_run0 :=
  box27686_12_gram200_run0_eq

def box27686_12_gram200 : Tree 12 := .close 30 0x85b995b89873b573957385735371974095b8b39885a787a375a387939873b5738573a35140319740b7a8b39875a38793b78398735371437175317031
private theorem box27686_12_gram200_checked : box27686_12_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram199_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram200_run (by decide +kernel)

private def box27686_12_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram199_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b5735273ba81b7815371b7a8b398b19875a38793b193ba839873917381739740b39887939873a2739073a34140313270974087a3a471a37143717031))).map Grid.toRows)
private def box27686_12_gram201_run0 : Option (Grid 12) := box27686_12_gram201_run0Rows.map Grid.ofRows
private theorem box27686_12_gram201_run0_eq : (box27686_12_gram199_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b5735273ba81b7815371b7a8b398b19875a38793b193ba839873917381739740b39887939873a2739073a34140313270974087a3a471a37143717031)) = box27686_12_gram201_run0 := by decide +kernel

private def box27686_12_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram201_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_12_gram201_run32 : Option (Grid 12) := box27686_12_gram201_run32Rows.map Grid.ofRows
private theorem box27686_12_gram201_run32_eq : (box27686_12_gram201_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_12_gram201_run32 := by decide +kernel

private theorem box27686_12_gram201_run : box27686_12_gram199_right.bind (run row27686Orientation.signs 33 0x52b6b265b2a3b5735273ba81b7815371b7a8b398b19875a38793b193ba839873917381739740b39887939873a2739073a34140313270974087a3a471a37143717031) = box27686_12_gram201_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b2a3b5735273ba81b7815371b7a8b398b19875a38793b193ba839873917381739740b39887939873a2739073a34140313270974087a3a471a37143717031 box27686_12_gram201_run0_eq (box27686_12_gram201_run32_eq)

def box27686_12_gram201 : Tree 12 := .close 33 0x52b6b265b2a3b5735273ba81b7815371b7a8b398b19875a38793b193ba839873917381739740b39887939873a2739073a34140313270974087a3a471a37143717031
private theorem box27686_12_gram201_checked : box27686_12_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram199_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram201_run (by decide +kernel)

def box27686_12_gram199 : Tree 12 := .split 14 0x984084a78793849380739840974084a787a387938493907380737031 1 7 (-124759481587752) box27686_12_gram200 box27686_12_gram201
private theorem box27686_12_gram199_checked : box27686_12_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram195_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram199_run box27686_12_gram199_left_eq box27686_12_gram199_right_eq box27686_12_gram200_checked box27686_12_gram201_checked

def box27686_12_gram195 : Tree 12 := .split 7 0x98a3a94080a3a341a041a471a051 3 7 (2293395587369) box27686_12_gram196 box27686_12_gram199
private theorem box27686_12_gram195_checked : box27686_12_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram194_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram195_run box27686_12_gram195_left_eq box27686_12_gram195_right_eq box27686_12_gram196_checked box27686_12_gram199_checked

private def box27686_12_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram194_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_12_gram202_run0 : Option (Grid 12) := box27686_12_gram202_run0Rows.map Grid.ofRows
private theorem box27686_12_gram202_run0_eq : (box27686_12_gram194_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_12_gram202_run0 := by decide +kernel

private theorem box27686_12_gram202_run : box27686_12_gram194_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_12_gram202_run0 :=
  box27686_12_gram202_run0_eq

def box27686_12_gram202 : Tree 12 := .close 1 0xa031
private theorem box27686_12_gram202_checked : box27686_12_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram194_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram202_run (by decide +kernel)

def box27686_12_gram194 : Tree 12 := .split 8 0x97409741a93140315073914343717031 1 10 (181610267990391) box27686_12_gram195 box27686_12_gram202
private theorem box27686_12_gram194_checked : box27686_12_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram192_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram194_run box27686_12_gram194_left_eq box27686_12_gram194_right_eq box27686_12_gram195_checked box27686_12_gram202_checked

def box27686_12_gram192 : Tree 12 := .split 2 0x87a375a3 1 7 (-136392300865727) box27686_12_gram193 box27686_12_gram194
private theorem box27686_12_gram192_checked : box27686_12_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram180_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram192_run box27686_12_gram192_left_eq box27686_12_gram192_right_eq box27686_12_gram193_checked box27686_12_gram194_checked

def box27686_12_gram180 : Tree 12 := .split 5 0x437575a154a1a451a351 3 7 (-9700476232996) box27686_12_gram181 box27686_12_gram192
theorem box27686_12_gram180_checked : box27686_12_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram128_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram180_run box27686_12_gram180_left_eq box27686_12_gram180_right_eq box27686_12_gram181_checked box27686_12_gram192_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

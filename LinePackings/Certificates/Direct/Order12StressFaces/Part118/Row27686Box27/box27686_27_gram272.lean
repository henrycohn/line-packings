module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram166_right.bind (run row27686Orientation.signs 3 0x75a382a1a351))).map Grid.toRows)
private def box27686_27_gram272_run0 : Option (Grid 12) := box27686_27_gram272_run0Rows.map Grid.ofRows
private theorem box27686_27_gram272_run0_eq : (box27686_27_gram166_right.bind (run row27686Orientation.signs 3 0x75a382a1a351)) = box27686_27_gram272_run0 := by decide +kernel

private theorem box27686_27_gram272_run : box27686_27_gram166_right.bind (run row27686Orientation.signs 3 0x75a382a1a351) = box27686_27_gram272_run0 :=
  box27686_27_gram272_run0_eq

private def box27686_27_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram272_run0 0 0 1 7 (-160479349897997) false).map Grid.toRows)
private def box27686_27_gram272_left : Option (Grid 12) := box27686_27_gram272_leftRows.map Grid.ofRows
private theorem box27686_27_gram272_left_eq : splitChild? row27686Orientation.signs box27686_27_gram272_run0 0 0 1 7 (-160479349897997) false = box27686_27_gram272_left := by decide +kernel

private def box27686_27_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram272_run0 0 0 1 7 (-160479349897997) true).map Grid.toRows)
private def box27686_27_gram272_right : Option (Grid 12) := box27686_27_gram272_rightRows.map Grid.ofRows
private theorem box27686_27_gram272_right_eq : splitChild? row27686Orientation.signs box27686_27_gram272_run0 0 0 1 7 (-160479349897997) true = box27686_27_gram272_right := by decide +kernel

private def box27686_27_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram272_left.bind (run row27686Orientation.signs 4 0x307171a5a1757531))).map Grid.toRows)
private def box27686_27_gram273_run0 : Option (Grid 12) := box27686_27_gram273_run0Rows.map Grid.ofRows
private theorem box27686_27_gram273_run0_eq : (box27686_27_gram272_left.bind (run row27686Orientation.signs 4 0x307171a5a1757531)) = box27686_27_gram273_run0 := by decide +kernel

private theorem box27686_27_gram273_run : box27686_27_gram272_left.bind (run row27686Orientation.signs 4 0x307171a5a1757531) = box27686_27_gram273_run0 :=
  box27686_27_gram273_run0_eq

def box27686_27_gram273 : Tree 12 := .close 4 0x307171a5a1757531
private theorem box27686_27_gram273_checked : box27686_27_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram272_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram273_run (by decide +kernel)

private def box27686_27_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram272_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_27_gram274_run0 : Option (Grid 12) := box27686_27_gram274_run0Rows.map Grid.ofRows
private theorem box27686_27_gram274_run0_eq : (box27686_27_gram272_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_27_gram274_run0 := by decide +kernel

private theorem box27686_27_gram274_run : box27686_27_gram272_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_27_gram274_run0 :=
  box27686_27_gram274_run0_eq

private def box27686_27_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram274_run0 0 0 3 7 (-3022811876381) false).map Grid.toRows)
private def box27686_27_gram274_left : Option (Grid 12) := box27686_27_gram274_leftRows.map Grid.ofRows
private theorem box27686_27_gram274_left_eq : splitChild? row27686Orientation.signs box27686_27_gram274_run0 0 0 3 7 (-3022811876381) false = box27686_27_gram274_left := by decide +kernel

private def box27686_27_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram274_run0 0 0 3 7 (-3022811876381) true).map Grid.toRows)
private def box27686_27_gram274_right : Option (Grid 12) := box27686_27_gram274_rightRows.map Grid.ofRows
private theorem box27686_27_gram274_right_eq : splitChild? row27686Orientation.signs box27686_27_gram274_run0 0 0 3 7 (-3022811876381) true = box27686_27_gram274_right := by decide +kernel

private def box27686_27_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram274_left.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_27_gram275_run0 : Option (Grid 12) := box27686_27_gram275_run0Rows.map Grid.ofRows
private theorem box27686_27_gram275_run0_eq : (box27686_27_gram274_left.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_27_gram275_run0 := by decide +kernel

private theorem box27686_27_gram275_run : box27686_27_gram274_left.bind (run row27686Orientation.signs 2 0x50737031) = box27686_27_gram275_run0 :=
  box27686_27_gram275_run0_eq

private def box27686_27_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram275_run0 0 0 1 10 (186106470885519) false).map Grid.toRows)
private def box27686_27_gram275_left : Option (Grid 12) := box27686_27_gram275_leftRows.map Grid.ofRows
private theorem box27686_27_gram275_left_eq : splitChild? row27686Orientation.signs box27686_27_gram275_run0 0 0 1 10 (186106470885519) false = box27686_27_gram275_left := by decide +kernel

private def box27686_27_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram275_run0 0 0 1 10 (186106470885519) true).map Grid.toRows)
private def box27686_27_gram275_right : Option (Grid 12) := box27686_27_gram275_rightRows.map Grid.ofRows
private theorem box27686_27_gram275_right_eq : splitChild? row27686Orientation.signs box27686_27_gram275_run0 0 0 1 10 (186106470885519) true = box27686_27_gram275_right := by decide +kernel

private def box27686_27_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram275_left.bind (run row27686Orientation.signs 13 0x847587a185a187a375a381a380a384a154a1a471a451a051a031))).map Grid.toRows)
private def box27686_27_gram276_run0 : Option (Grid 12) := box27686_27_gram276_run0Rows.map Grid.ofRows
private theorem box27686_27_gram276_run0_eq : (box27686_27_gram275_left.bind (run row27686Orientation.signs 13 0x847587a185a187a375a381a380a384a154a1a471a451a051a031)) = box27686_27_gram276_run0 := by decide +kernel

private theorem box27686_27_gram276_run : box27686_27_gram275_left.bind (run row27686Orientation.signs 13 0x847587a185a187a375a381a380a384a154a1a471a451a051a031) = box27686_27_gram276_run0 :=
  box27686_27_gram276_run0_eq

private def box27686_27_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram276_run0 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram276_left : Option (Grid 12) := box27686_27_gram276_leftRows.map Grid.ofRows
private theorem box27686_27_gram276_left_eq : splitChild? row27686Orientation.signs box27686_27_gram276_run0 0 0 1 7 (-139537192592443) false = box27686_27_gram276_left := by decide +kernel

private def box27686_27_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram276_run0 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram276_right : Option (Grid 12) := box27686_27_gram276_rightRows.map Grid.ofRows
private theorem box27686_27_gram276_right_eq : splitChild? row27686Orientation.signs box27686_27_gram276_run0 0 0 1 7 (-139537192592443) true = box27686_27_gram276_right := by decide +kernel

private def box27686_27_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram276_left.bind (run row27686Orientation.signs 15 0xa3519840974084939073847140319870974084a1a4715371437197417031))).map Grid.toRows)
private def box27686_27_gram277_run0 : Option (Grid 12) := box27686_27_gram277_run0Rows.map Grid.ofRows
private theorem box27686_27_gram277_run0_eq : (box27686_27_gram276_left.bind (run row27686Orientation.signs 15 0xa3519840974084939073847140319870974084a1a4715371437197417031)) = box27686_27_gram277_run0 := by decide +kernel

private theorem box27686_27_gram277_run : box27686_27_gram276_left.bind (run row27686Orientation.signs 15 0xa3519840974084939073847140319870974084a1a4715371437197417031) = box27686_27_gram277_run0 :=
  box27686_27_gram277_run0_eq

private def box27686_27_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram277_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
private def box27686_27_gram277_left : Option (Grid 12) := box27686_27_gram277_leftRows.map Grid.ofRows
private theorem box27686_27_gram277_left_eq : splitChild? row27686Orientation.signs box27686_27_gram277_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram277_left := by decide +kernel

private def box27686_27_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram277_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
private def box27686_27_gram277_right : Option (Grid 12) := box27686_27_gram277_rightRows.map Grid.ofRows
private theorem box27686_27_gram277_right_eq : splitChild? row27686Orientation.signs box27686_27_gram277_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram277_right := by decide +kernel

private def box27686_27_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram277_left.bind (run row27686Orientation.signs 22 0x917497a391a3a973a341a490a9b898739073ba819740b198b1939873917340319740b39887a3987343717031))).map Grid.toRows)
private def box27686_27_gram278_run0 : Option (Grid 12) := box27686_27_gram278_run0Rows.map Grid.ofRows
private theorem box27686_27_gram278_run0_eq : (box27686_27_gram277_left.bind (run row27686Orientation.signs 22 0x917497a391a3a973a341a490a9b898739073ba819740b198b1939873917340319740b39887a3987343717031)) = box27686_27_gram278_run0 := by decide +kernel

private theorem box27686_27_gram278_run : box27686_27_gram277_left.bind (run row27686Orientation.signs 22 0x917497a391a3a973a341a490a9b898739073ba819740b198b1939873917340319740b39887a3987343717031) = box27686_27_gram278_run0 :=
  box27686_27_gram278_run0_eq

def box27686_27_gram278 : Tree 12 := .close 22 0x917497a391a3a973a341a490a9b898739073ba819740b198b1939873917340319740b39887a3987343717031
private theorem box27686_27_gram278_checked : box27686_27_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram277_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram278_run (by decide +kernel)

private def box27686_27_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram277_right.bind (run row27686Orientation.signs 32 0x319797b57194917497a375a391a3b793b5739573b753a351b3a9a9b895b8b7a8ba98b37575a3a9739873b5738573ba81b7815371a351b7a8b19887a375a381a38793b193ba83a983987391735371a3519740b39887a375a398739073537175317031))).map Grid.toRows)
private def box27686_27_gram279_run0 : Option (Grid 12) := box27686_27_gram279_run0Rows.map Grid.ofRows
private theorem box27686_27_gram279_run0_eq : (box27686_27_gram277_right.bind (run row27686Orientation.signs 32 0x319797b57194917497a375a391a3b793b5739573b753a351b3a9a9b895b8b7a8ba98b37575a3a9739873b5738573ba81b7815371a351b7a8b19887a375a381a38793b193ba83a983987391735371a3519740b39887a375a398739073537175317031)) = box27686_27_gram279_run0 := by decide +kernel

private def box27686_27_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram279_run0.bind (run row27686Orientation.signs 17 0x319797b57194917497a375a391a3b793b5739573b753a351b3a9a9b895b8b7a8ba98))).map Grid.toRows)
private def box27686_27_gram279_run32 : Option (Grid 12) := box27686_27_gram279_run32Rows.map Grid.ofRows
private theorem box27686_27_gram279_run32_eq : (box27686_27_gram279_run0.bind (run row27686Orientation.signs 17 0x319797b57194917497a375a391a3b793b5739573b753a351b3a9a9b895b8b7a8ba98)) = box27686_27_gram279_run32 := by decide +kernel

private theorem box27686_27_gram279_run : box27686_27_gram277_right.bind (run row27686Orientation.signs 49 0x319797b57194917497a375a391a3b793b5739573b753a351b3a9a9b895b8b7a8ba98b37575a3a9739873b5738573ba81b7815371a351b7a8b19887a375a381a38793b193ba83a983987391735371a3519740b39887a375a398739073537175317031) = box27686_27_gram279_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x319797b57194917497a375a391a3b793b5739573b753a351b3a9a9b895b8b7a8ba98b37575a3a9739873b5738573ba81b7815371a351b7a8b19887a375a381a38793b193ba83a983987391735371a3519740b39887a375a398739073537175317031 box27686_27_gram279_run0_eq (box27686_27_gram279_run32_eq)

def box27686_27_gram279 : Tree 12 := .close 49 0x319797b57194917497a375a391a3b793b5739573b753a351b3a9a9b895b8b7a8ba98b37575a3a9739873b5738573ba81b7815371a351b7a8b19887a375a381a38793b193ba83a983987391735371a3519740b39887a375a398739073537175317031
private theorem box27686_27_gram279_checked : box27686_27_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram277_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram279_run (by decide +kernel)

def box27686_27_gram277 : Tree 12 := .split 15 0xa3519840974084939073847140319870974084a1a4715371437197417031 3 7 (-14799633971490) box27686_27_gram278 box27686_27_gram279
private theorem box27686_27_gram277_checked : box27686_27_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram276_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram277_run box27686_27_gram277_left_eq box27686_27_gram277_right_eq box27686_27_gram278_checked box27686_27_gram279_checked

private def box27686_27_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram276_right.bind (run row27686Orientation.signs 8 0x98408493974140319810914384714371))).map Grid.toRows)
private def box27686_27_gram280_run0 : Option (Grid 12) := box27686_27_gram280_run0Rows.map Grid.ofRows
private theorem box27686_27_gram280_run0_eq : (box27686_27_gram276_right.bind (run row27686Orientation.signs 8 0x98408493974140319810914384714371)) = box27686_27_gram280_run0 := by decide +kernel

private theorem box27686_27_gram280_run : box27686_27_gram276_right.bind (run row27686Orientation.signs 8 0x98408493974140319810914384714371) = box27686_27_gram280_run0 :=
  box27686_27_gram280_run0_eq

private def box27686_27_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram280_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
private def box27686_27_gram280_left : Option (Grid 12) := box27686_27_gram280_leftRows.map Grid.ofRows
private theorem box27686_27_gram280_left_eq : splitChild? row27686Orientation.signs box27686_27_gram280_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram280_left := by decide +kernel

private def box27686_27_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram280_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
private def box27686_27_gram280_right : Option (Grid 12) := box27686_27_gram280_rightRows.map Grid.ofRows
private theorem box27686_27_gram280_right_eq : splitChild? row27686Orientation.signs box27686_27_gram280_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram280_right := by decide +kernel

private def box27686_27_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram280_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b375b7a375a3b573ba81b7815371b7a8b398b1988793b193a9739873917375a19740b39887a3a9839873a173a3717031974087a371a370a3))).map Grid.toRows)
private def box27686_27_gram281_run0 : Option (Grid 12) := box27686_27_gram281_run0Rows.map Grid.ofRows
private theorem box27686_27_gram281_run0_eq : (box27686_27_gram280_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b375b7a375a3b573ba81b7815371b7a8b398b1988793b193a9739873917375a19740b39887a3a9839873a173a3717031974087a371a370a3)) = box27686_27_gram281_run0 := by decide +kernel

private theorem box27686_27_gram281_run : box27686_27_gram280_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b375b7a375a3b573ba81b7815371b7a8b398b1988793b193a9739873917375a19740b39887a3a9839873a173a3717031974087a371a370a3) = box27686_27_gram281_run0 :=
  box27686_27_gram281_run0_eq

def box27686_27_gram281 : Tree 12 := .close 32 0xb793b753b3a9a9b8b375b7a375a3b573ba81b7815371b7a8b398b1988793b193a9739873917375a19740b39887a3a9839873a173a3717031974087a371a370a3
private theorem box27686_27_gram281_checked : box27686_27_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram280_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram281_run (by decide +kernel)

private def box27686_27_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram280_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_27_gram282_run0 : Option (Grid 12) := box27686_27_gram282_run0Rows.map Grid.ofRows
private theorem box27686_27_gram282_run0_eq : (box27686_27_gram280_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram282_run0 := by decide +kernel

private theorem box27686_27_gram282_run : box27686_27_gram280_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram282_run0 :=
  box27686_27_gram282_run0_eq

private def box27686_27_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram282_run0 0 0 1 10 (174740476325828) false).map Grid.toRows)
private def box27686_27_gram282_left : Option (Grid 12) := box27686_27_gram282_leftRows.map Grid.ofRows
private theorem box27686_27_gram282_left_eq : splitChild? row27686Orientation.signs box27686_27_gram282_run0 0 0 1 10 (174740476325828) false = box27686_27_gram282_left := by decide +kernel

private def box27686_27_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram282_run0 0 0 1 10 (174740476325828) true).map Grid.toRows)
private def box27686_27_gram282_right : Option (Grid 12) := box27686_27_gram282_rightRows.map Grid.ofRows
private theorem box27686_27_gram282_right_eq : splitChild? row27686Orientation.signs box27686_27_gram282_run0 0 0 1 10 (174740476325828) true = box27686_27_gram282_right := by decide +kernel

private def box27686_27_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram282_left.bind (run row27686Orientation.signs 11 0xb7a8ba81b398b1939873917387a1974087a381a3a341))).map Grid.toRows)
private def box27686_27_gram283_run0 : Option (Grid 12) := box27686_27_gram283_run0Rows.map Grid.ofRows
private theorem box27686_27_gram283_run0_eq : (box27686_27_gram282_left.bind (run row27686Orientation.signs 11 0xb7a8ba81b398b1939873917387a1974087a381a3a341)) = box27686_27_gram283_run0 := by decide +kernel

private theorem box27686_27_gram283_run : box27686_27_gram282_left.bind (run row27686Orientation.signs 11 0xb7a8ba81b398b1939873917387a1974087a381a3a341) = box27686_27_gram283_run0 :=
  box27686_27_gram283_run0_eq

private def box27686_27_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram283_run0 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram283_left : Option (Grid 12) := box27686_27_gram283_leftRows.map Grid.ofRows
private theorem box27686_27_gram283_left_eq : splitChild? row27686Orientation.signs box27686_27_gram283_run0 0 0 1 7 (-129066113939666) false = box27686_27_gram283_left := by decide +kernel

private def box27686_27_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram283_run0 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram283_right : Option (Grid 12) := box27686_27_gram283_rightRows.map Grid.ofRows
private theorem box27686_27_gram283_right_eq : splitChild? row27686Orientation.signs box27686_27_gram283_run0 0 0 1 7 (-129066113939666) true = box27686_27_gram283_right := by decide +kernel

private def box27686_27_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram283_left.bind (run row27686Orientation.signs 28 0xb793b753b3a9a9b8b375b7a3a973b573ba81b7819740b398b19881a38793b193a9839873917340319740b3a887a3907375a1a37143717031))).map Grid.toRows)
private def box27686_27_gram284_run0 : Option (Grid 12) := box27686_27_gram284_run0Rows.map Grid.ofRows
private theorem box27686_27_gram284_run0_eq : (box27686_27_gram283_left.bind (run row27686Orientation.signs 28 0xb793b753b3a9a9b8b375b7a3a973b573ba81b7819740b398b19881a38793b193a9839873917340319740b3a887a3907375a1a37143717031)) = box27686_27_gram284_run0 := by decide +kernel

private theorem box27686_27_gram284_run : box27686_27_gram283_left.bind (run row27686Orientation.signs 28 0xb793b753b3a9a9b8b375b7a3a973b573ba81b7819740b398b19881a38793b193a9839873917340319740b3a887a3907375a1a37143717031) = box27686_27_gram284_run0 :=
  box27686_27_gram284_run0_eq

def box27686_27_gram284 : Tree 12 := .close 28 0xb793b753b3a9a9b8b375b7a3a973b573ba81b7819740b398b19881a38793b193a9839873917340319740b3a887a3907375a1a37143717031
private theorem box27686_27_gram284_checked : box27686_27_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram283_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram284_run (by decide +kernel)

private def box27686_27_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram283_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b3a9a9b8b7a887a1ba81a940b398b19881a390a3b193987391733270a9409740b37587a3a983b783a073907387a175a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram285_run0 : Option (Grid 12) := box27686_27_gram285_run0Rows.map Grid.ofRows
private theorem box27686_27_gram285_run0_eq : (box27686_27_gram283_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b3a9a9b8b7a887a1ba81a940b398b19881a390a3b193987391733270a9409740b37587a3a983b783a073907387a175a1a471a3717031)) = box27686_27_gram285_run0 := by decide +kernel

private theorem box27686_27_gram285_run : box27686_27_gram283_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b3a9a9b8b7a887a1ba81a940b398b19881a390a3b193987391733270a9409740b37587a3a983b783a073907387a175a1a471a3717031) = box27686_27_gram285_run0 :=
  box27686_27_gram285_run0_eq

def box27686_27_gram285 : Tree 12 := .close 32 0x52b6b265b573b2735273b3a9a9b8b7a887a1ba81a940b398b19881a390a3b193987391733270a9409740b37587a3a983b783a073907387a175a1a471a3717031
private theorem box27686_27_gram285_checked : box27686_27_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram283_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram285_run (by decide +kernel)

def box27686_27_gram283 : Tree 12 := .split 11 0xb7a8ba81b398b1939873917387a1974087a381a3a341 1 7 (-129066113939666) box27686_27_gram284 box27686_27_gram285
private theorem box27686_27_gram283_checked : box27686_27_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram282_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram283_run box27686_27_gram283_left_eq box27686_27_gram283_right_eq box27686_27_gram284_checked box27686_27_gram285_checked

private def box27686_27_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram282_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_27_gram286_run0 : Option (Grid 12) := box27686_27_gram286_run0Rows.map Grid.ofRows
private theorem box27686_27_gram286_run0_eq : (box27686_27_gram282_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_27_gram286_run0 := by decide +kernel

private theorem box27686_27_gram286_run : box27686_27_gram282_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_27_gram286_run0 :=
  box27686_27_gram286_run0_eq

def box27686_27_gram286 : Tree 12 := .close 1 0xa031
private theorem box27686_27_gram286_checked : box27686_27_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram282_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram286_run (by decide +kernel)

def box27686_27_gram282 : Tree 12 := .split 1 0x7031 1 10 (174740476325828) box27686_27_gram283 box27686_27_gram286
private theorem box27686_27_gram282_checked : box27686_27_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram280_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram282_run box27686_27_gram282_left_eq box27686_27_gram282_right_eq box27686_27_gram283_checked box27686_27_gram286_checked

def box27686_27_gram280 : Tree 12 := .split 8 0x98408493974140319810914384714371 3 7 (-14799633971490) box27686_27_gram281 box27686_27_gram282
private theorem box27686_27_gram280_checked : box27686_27_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram276_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram280_run box27686_27_gram280_left_eq box27686_27_gram280_right_eq box27686_27_gram281_checked box27686_27_gram282_checked

def box27686_27_gram276 : Tree 12 := .split 13 0x847587a185a187a375a381a380a384a154a1a471a451a051a031 1 7 (-139537192592443) box27686_27_gram277 box27686_27_gram280
private theorem box27686_27_gram276_checked : box27686_27_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram275_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram276_run box27686_27_gram276_left_eq box27686_27_gram276_right_eq box27686_27_gram277_checked box27686_27_gram280_checked

private def box27686_27_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram275_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_27_gram287_run0 : Option (Grid 12) := box27686_27_gram287_run0Rows.map Grid.ofRows
private theorem box27686_27_gram287_run0_eq : (box27686_27_gram275_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_27_gram287_run0 := by decide +kernel

private theorem box27686_27_gram287_run : box27686_27_gram275_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_27_gram287_run0 :=
  box27686_27_gram287_run0_eq

def box27686_27_gram287 : Tree 12 := .close 1 0xa031
private theorem box27686_27_gram287_checked : box27686_27_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram275_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram287_run (by decide +kernel)

def box27686_27_gram275 : Tree 12 := .split 2 0x50737031 1 10 (186106470885519) box27686_27_gram276 box27686_27_gram287
private theorem box27686_27_gram275_checked : box27686_27_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram274_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram275_run box27686_27_gram275_left_eq box27686_27_gram275_right_eq box27686_27_gram276_checked box27686_27_gram287_checked

private theorem box27686_27_gram288_run : box27686_27_gram274_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram274_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram274_right

private def box27686_27_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram274_right 0 0 1 10 (186368748198401) false).map Grid.toRows)
private def box27686_27_gram288_left : Option (Grid 12) := box27686_27_gram288_leftRows.map Grid.ofRows
private theorem box27686_27_gram288_left_eq : splitChild? row27686Orientation.signs box27686_27_gram274_right 0 0 1 10 (186368748198401) false = box27686_27_gram288_left := by decide +kernel

private def box27686_27_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram274_right 0 0 1 10 (186368748198401) true).map Grid.toRows)
private def box27686_27_gram288_right : Option (Grid 12) := box27686_27_gram288_rightRows.map Grid.ofRows
private theorem box27686_27_gram288_right_eq : splitChild? row27686Orientation.signs box27686_27_gram274_right 0 0 1 10 (186368748198401) true = box27686_27_gram288_right := by decide +kernel

private def box27686_27_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram288_left.bind (run row27686Orientation.signs 3 0x954175a381a3))).map Grid.toRows)
private def box27686_27_gram289_run0 : Option (Grid 12) := box27686_27_gram289_run0Rows.map Grid.ofRows
private theorem box27686_27_gram289_run0_eq : (box27686_27_gram288_left.bind (run row27686Orientation.signs 3 0x954175a381a3)) = box27686_27_gram289_run0 := by decide +kernel

private theorem box27686_27_gram289_run : box27686_27_gram288_left.bind (run row27686Orientation.signs 3 0x954175a381a3) = box27686_27_gram289_run0 :=
  box27686_27_gram289_run0_eq

private def box27686_27_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram289_run0 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram289_left : Option (Grid 12) := box27686_27_gram289_leftRows.map Grid.ofRows
private theorem box27686_27_gram289_left_eq : splitChild? row27686Orientation.signs box27686_27_gram289_run0 0 0 1 7 (-139537192592443) false = box27686_27_gram289_left := by decide +kernel

private def box27686_27_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram289_run0 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram289_right : Option (Grid 12) := box27686_27_gram289_rightRows.map Grid.ofRows
private theorem box27686_27_gram289_right_eq : splitChild? row27686Orientation.signs box27686_27_gram289_run0 0 0 1 7 (-139537192592443) true = box27686_27_gram289_right := by decide +kernel

private def box27686_27_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram289_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531))).map Grid.toRows)
private def box27686_27_gram290_run0 : Option (Grid 12) := box27686_27_gram290_run0Rows.map Grid.ofRows
private theorem box27686_27_gram290_run0_eq : (box27686_27_gram289_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531)) = box27686_27_gram290_run0 := by decide +kernel

private theorem box27686_27_gram290_run : box27686_27_gram289_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531) = box27686_27_gram290_run0 :=
  box27686_27_gram290_run0_eq

def box27686_27_gram290 : Tree 12 := .close 5 0xa751753171a5a1757531
private theorem box27686_27_gram290_checked : box27686_27_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram289_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram290_run (by decide +kernel)

private def box27686_27_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram289_right.bind (run row27686Orientation.signs 13 0x984080a38471a03187a381a3a341403187a184a1a47143719741))).map Grid.toRows)
private def box27686_27_gram291_run0 : Option (Grid 12) := box27686_27_gram291_run0Rows.map Grid.ofRows
private theorem box27686_27_gram291_run0_eq : (box27686_27_gram289_right.bind (run row27686Orientation.signs 13 0x984080a38471a03187a381a3a341403187a184a1a47143719741)) = box27686_27_gram291_run0 := by decide +kernel

private theorem box27686_27_gram291_run : box27686_27_gram289_right.bind (run row27686Orientation.signs 13 0x984080a38471a03187a381a3a341403187a184a1a47143719741) = box27686_27_gram291_run0 :=
  box27686_27_gram291_run0_eq

private def box27686_27_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram291_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram291_left : Option (Grid 12) := box27686_27_gram291_leftRows.map Grid.ofRows
private theorem box27686_27_gram291_left_eq : splitChild? row27686Orientation.signs box27686_27_gram291_run0 0 0 3 7 (8754010218727) false = box27686_27_gram291_left := by decide +kernel

private def box27686_27_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram291_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram291_right : Option (Grid 12) := box27686_27_gram291_rightRows.map Grid.ofRows
private theorem box27686_27_gram291_right_eq : splitChild? row27686Orientation.signs box27686_27_gram291_run0 0 0 3 7 (8754010218727) true = box27686_27_gram291_right := by decide +kernel

private theorem box27686_27_gram292_run : box27686_27_gram291_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram291_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram291_left

private def box27686_27_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram291_left 0 0 1 10 (175073129379815) false).map Grid.toRows)
private def box27686_27_gram292_left : Option (Grid 12) := box27686_27_gram292_leftRows.map Grid.ofRows
private theorem box27686_27_gram292_left_eq : splitChild? row27686Orientation.signs box27686_27_gram291_left 0 0 1 10 (175073129379815) false = box27686_27_gram292_left := by decide +kernel

private def box27686_27_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram291_left 0 0 1 10 (175073129379815) true).map Grid.toRows)
private def box27686_27_gram292_right : Option (Grid 12) := box27686_27_gram292_rightRows.map Grid.ofRows
private theorem box27686_27_gram292_right_eq : splitChild? row27686Orientation.signs box27686_27_gram291_left 0 0 1 10 (175073129379815) true = box27686_27_gram292_right := by decide +kernel

private theorem box27686_27_gram293_run : box27686_27_gram292_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram292_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram292_left

private def box27686_27_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram292_left 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram293_left : Option (Grid 12) := box27686_27_gram293_leftRows.map Grid.ofRows
private theorem box27686_27_gram293_left_eq : splitChild? row27686Orientation.signs box27686_27_gram292_left 0 0 1 7 (-129066113939666) false = box27686_27_gram293_left := by decide +kernel

private def box27686_27_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram292_left 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram293_right : Option (Grid 12) := box27686_27_gram293_rightRows.map Grid.ofRows
private theorem box27686_27_gram293_right_eq : splitChild? row27686Orientation.signs box27686_27_gram292_left 0 0 1 7 (-129066113939666) true = box27686_27_gram293_right := by decide +kernel

private def box27686_27_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram293_left.bind (run row27686Orientation.signs 32 0xb79597a3b7839573b75387535371974085b9b3a9a9b895b8b7a8b5988793ba83a9739873b57395738573907385a19740b3a8b39887a375a381a38793a983b78398739073a3414031974087a3a471a3715371437175317031))).map Grid.toRows)
private def box27686_27_gram294_run0 : Option (Grid 12) := box27686_27_gram294_run0Rows.map Grid.ofRows
private theorem box27686_27_gram294_run0_eq : (box27686_27_gram293_left.bind (run row27686Orientation.signs 32 0xb79597a3b7839573b75387535371974085b9b3a9a9b895b8b7a8b5988793ba83a9739873b57395738573907385a19740b3a8b39887a375a381a38793a983b78398739073a3414031974087a3a471a3715371437175317031)) = box27686_27_gram294_run0 := by decide +kernel

private def box27686_27_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram294_run0.bind (run row27686Orientation.signs 12 0xb79597a3b7839573b75387535371974085b9b3a9a9b895b8))).map Grid.toRows)
private def box27686_27_gram294_run32 : Option (Grid 12) := box27686_27_gram294_run32Rows.map Grid.ofRows
private theorem box27686_27_gram294_run32_eq : (box27686_27_gram294_run0.bind (run row27686Orientation.signs 12 0xb79597a3b7839573b75387535371974085b9b3a9a9b895b8)) = box27686_27_gram294_run32 := by decide +kernel

private theorem box27686_27_gram294_run : box27686_27_gram293_left.bind (run row27686Orientation.signs 44 0xb79597a3b7839573b75387535371974085b9b3a9a9b895b8b7a8b5988793ba83a9739873b57395738573907385a19740b3a8b39887a375a381a38793a983b78398739073a3414031974087a3a471a3715371437175317031) = box27686_27_gram294_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb79597a3b7839573b75387535371974085b9b3a9a9b895b8b7a8b5988793ba83a9739873b57395738573907385a19740b3a8b39887a375a381a38793a983b78398739073a3414031974087a3a471a3715371437175317031 box27686_27_gram294_run0_eq (box27686_27_gram294_run32_eq)

def box27686_27_gram294 : Tree 12 := .close 44 0xb79597a3b7839573b75387535371974085b9b3a9a9b895b8b7a8b5988793ba83a9739873b57395738573907385a19740b3a8b39887a375a381a38793a983b78398739073a3414031974087a3a471a3715371437175317031
private theorem box27686_27_gram294_checked : box27686_27_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram293_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram294_run (by decide +kernel)

private def box27686_27_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram293_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b2735273b3a9a9b8b7a8ba81b398b19875a3b193a9739873917387a19740b3a897a387a381a3a983a34140313270a940a983a47143717031))).map Grid.toRows)
private def box27686_27_gram295_run0 : Option (Grid 12) := box27686_27_gram295_run0Rows.map Grid.ofRows
private theorem box27686_27_gram295_run0_eq : (box27686_27_gram293_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b2735273b3a9a9b8b7a8ba81b398b19875a3b193a9739873917387a19740b3a897a387a381a3a983a34140313270a940a983a47143717031)) = box27686_27_gram295_run0 := by decide +kernel

private theorem box27686_27_gram295_run : box27686_27_gram293_right.bind (run row27686Orientation.signs 31 0x52b6b265b573b2735273b3a9a9b8b7a8ba81b398b19875a3b193a9739873917387a19740b3a897a387a381a3a983a34140313270a940a983a47143717031) = box27686_27_gram295_run0 :=
  box27686_27_gram295_run0_eq

def box27686_27_gram295 : Tree 12 := .close 31 0x52b6b265b573b2735273b3a9a9b8b7a8ba81b398b19875a3b193a9739873917387a19740b3a897a387a381a3a983a34140313270a940a983a47143717031
private theorem box27686_27_gram295_checked : box27686_27_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram293_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram295_run (by decide +kernel)

def box27686_27_gram293 : Tree 12 := .split 0 0x0 1 7 (-129066113939666) box27686_27_gram294 box27686_27_gram295
private theorem box27686_27_gram293_checked : box27686_27_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram292_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram293_run box27686_27_gram293_left_eq box27686_27_gram293_right_eq box27686_27_gram294_checked box27686_27_gram295_checked

private def box27686_27_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram292_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_27_gram296_run0 : Option (Grid 12) := box27686_27_gram296_run0Rows.map Grid.ofRows
private theorem box27686_27_gram296_run0_eq : (box27686_27_gram292_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_27_gram296_run0 := by decide +kernel

private theorem box27686_27_gram296_run : box27686_27_gram292_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_27_gram296_run0 :=
  box27686_27_gram296_run0_eq

def box27686_27_gram296 : Tree 12 := .close 1 0xa031
private theorem box27686_27_gram296_checked : box27686_27_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram292_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram296_run (by decide +kernel)

def box27686_27_gram292 : Tree 12 := .split 0 0x0 1 10 (175073129379815) box27686_27_gram293 box27686_27_gram296
private theorem box27686_27_gram292_checked : box27686_27_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram291_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram292_run box27686_27_gram292_left_eq box27686_27_gram292_right_eq box27686_27_gram293_checked box27686_27_gram296_checked

private def box27686_27_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram291_right.bind (run row27686Orientation.signs 3 0x507343717031))).map Grid.toRows)
private def box27686_27_gram297_run0 : Option (Grid 12) := box27686_27_gram297_run0Rows.map Grid.ofRows
private theorem box27686_27_gram297_run0_eq : (box27686_27_gram291_right.bind (run row27686Orientation.signs 3 0x507343717031)) = box27686_27_gram297_run0 := by decide +kernel

private theorem box27686_27_gram297_run : box27686_27_gram291_right.bind (run row27686Orientation.signs 3 0x507343717031) = box27686_27_gram297_run0 :=
  box27686_27_gram297_run0_eq

private def box27686_27_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram297_run0 0 0 1 10 (175073129379815) false).map Grid.toRows)
private def box27686_27_gram297_left : Option (Grid 12) := box27686_27_gram297_leftRows.map Grid.ofRows
private theorem box27686_27_gram297_left_eq : splitChild? row27686Orientation.signs box27686_27_gram297_run0 0 0 1 10 (175073129379815) false = box27686_27_gram297_left := by decide +kernel

private def box27686_27_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram297_run0 0 0 1 10 (175073129379815) true).map Grid.toRows)
private def box27686_27_gram297_right : Option (Grid 12) := box27686_27_gram297_rightRows.map Grid.ofRows
private theorem box27686_27_gram297_right_eq : splitChild? row27686Orientation.signs box27686_27_gram297_run0 0 0 1 10 (175073129379815) true = box27686_27_gram297_right := by decide +kernel

private def box27686_27_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram297_left.bind (run row27686Orientation.signs 32 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a39573a273ba8154715371a351a03132a0a940a9b875a381a3b1939873a273ba815371a351a031403132a09740b3a8b39891a5437587a375a381a390a370a3b19398739573a2735371a351403132a0a9409740b3a8b39891a5437587a375a390a370a398739573a27354715371a351a03132a0a940974075a390a3a2735371a351a031403132a0437587a375a354715371a35175a370a35371a351a03175a35371a3513270a94075a3a9839173a4715371a051))).map Grid.toRows)
private def box27686_27_gram298_run0 : Option (Grid 12) := box27686_27_gram298_run0Rows.map Grid.ofRows
private theorem box27686_27_gram298_run0_eq : (box27686_27_gram297_left.bind (run row27686Orientation.signs 32 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a39573a273ba8154715371a351a03132a0a940a9b875a381a3b1939873a273ba815371a351a031403132a09740b3a8b39891a5437587a375a381a390a370a3b19398739573a2735371a351403132a0a9409740b3a8b39891a5437587a375a390a370a398739573a27354715371a351a03132a0a940974075a390a3a2735371a351a031403132a0437587a375a354715371a35175a370a35371a351a03175a35371a3513270a94075a3a9839173a4715371a051)) = box27686_27_gram298_run0 := by decide +kernel

private def box27686_27_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram298_run0.bind (run row27686Orientation.signs 32 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a39573a273ba8154715371a351a03132a0a940a9b875a381a3b1939873a273ba815371a351a031403132a09740b3a8b39891a5437587a375a381a390a370a3b19398739573a2735371a351403132a0a9409740b3a8b39891a5437587a375a390a370a398739573a27354715371a351a03132a0))).map Grid.toRows)
private def box27686_27_gram298_run32 : Option (Grid 12) := box27686_27_gram298_run32Rows.map Grid.ofRows
private theorem box27686_27_gram298_run32_eq : (box27686_27_gram298_run0.bind (run row27686Orientation.signs 32 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a39573a273ba8154715371a351a03132a0a940a9b875a381a3b1939873a273ba815371a351a031403132a09740b3a8b39891a5437587a375a381a390a370a3b19398739573a2735371a351403132a0a9409740b3a8b39891a5437587a375a390a370a398739573a27354715371a351a03132a0)) = box27686_27_gram298_run32 := by decide +kernel

private def box27686_27_gram298_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram298_run32.bind (run row27686Orientation.signs 32 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a39573a273ba8154715371a351a03132a0a940a9b875a381a3b1939873a273ba815371a351a031403132a09740b3a8b39891a5))).map Grid.toRows)
private def box27686_27_gram298_run64 : Option (Grid 12) := box27686_27_gram298_run64Rows.map Grid.ofRows
private theorem box27686_27_gram298_run64_eq : (box27686_27_gram298_run32.bind (run row27686Orientation.signs 32 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a39573a273ba8154715371a351a03132a0a940a9b875a381a3b1939873a273ba815371a351a031403132a09740b3a8b39891a5)) = box27686_27_gram298_run64 := by decide +kernel

private def box27686_27_gram298_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram298_run64.bind (run row27686Orientation.signs 32 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940))).map Grid.toRows)
private def box27686_27_gram298_run96 : Option (Grid 12) := box27686_27_gram298_run96Rows.map Grid.ofRows
private theorem box27686_27_gram298_run96_eq : (box27686_27_gram298_run64.bind (run row27686Orientation.signs 32 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940)) = box27686_27_gram298_run96 := by decide +kernel

private def box27686_27_gram298_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram298_run96.bind (run row27686Orientation.signs 10 0x81a390a370a3b193a2735371a351a031403132a0))).map Grid.toRows)
private def box27686_27_gram298_run128 : Option (Grid 12) := box27686_27_gram298_run128Rows.map Grid.ofRows
private theorem box27686_27_gram298_run128_eq : (box27686_27_gram298_run96.bind (run row27686Orientation.signs 10 0x81a390a370a3b193a2735371a351a031403132a0)) = box27686_27_gram298_run128 := by decide +kernel

private theorem box27686_27_gram298_run : box27686_27_gram297_left.bind (run row27686Orientation.signs 138 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a39573a273ba8154715371a351a03132a0a940a9b875a381a3b1939873a273ba815371a351a031403132a09740b3a8b39891a5437587a375a381a390a370a3b19398739573a2735371a351403132a0a9409740b3a8b39891a5437587a375a390a370a398739573a27354715371a351a03132a0a940974075a390a3a2735371a351a031403132a0437587a375a354715371a35175a370a35371a351a03175a35371a3513270a94075a3a9839173a4715371a051) = box27686_27_gram298_run128 :=
  run_from_eq row27686Orientation.signs 32 106 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a39573a273ba8154715371a351a03132a0a940a9b875a381a3b1939873a273ba815371a351a031403132a09740b3a8b39891a5437587a375a381a390a370a3b19398739573a2735371a351403132a0a9409740b3a8b39891a5437587a375a390a370a398739573a27354715371a351a03132a0a940974075a390a3a2735371a351a031403132a0437587a375a354715371a35175a370a35371a351a03175a35371a3513270a94075a3a9839173a4715371a051 box27686_27_gram298_run0_eq (run_from_eq row27686Orientation.signs 32 74 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a39573a273ba8154715371a351a03132a0a940a9b875a381a3b1939873a273ba815371a351a031403132a09740b3a8b39891a5437587a375a381a390a370a3b19398739573a2735371a351403132a0a9409740b3a8b39891a5437587a375a390a370a398739573a27354715371a351a03132a0 box27686_27_gram298_run32_eq (run_from_eq row27686Orientation.signs 32 42 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a39573a273ba8154715371a351a03132a0a940a9b875a381a3b1939873a273ba815371a351a031403132a09740b3a8b39891a5 box27686_27_gram298_run64_eq (run_from_eq row27686Orientation.signs 32 10 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940 box27686_27_gram298_run96_eq (box27686_27_gram298_run128_eq))))

private def box27686_27_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram298_run128 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram298_left : Option (Grid 12) := box27686_27_gram298_leftRows.map Grid.ofRows
private theorem box27686_27_gram298_left_eq : splitChild? row27686Orientation.signs box27686_27_gram298_run128 0 0 1 7 (-129066113939666) false = box27686_27_gram298_left := by decide +kernel

private def box27686_27_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram298_run128 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram298_right : Option (Grid 12) := box27686_27_gram298_rightRows.map Grid.ofRows
private theorem box27686_27_gram298_right_eq : splitChild? row27686Orientation.signs box27686_27_gram298_run128 0 0 1 7 (-129066113939666) true = box27686_27_gram298_right := by decide +kernel

private def box27686_27_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram298_left.bind (run row27686Orientation.signs 7 0x31a771a5a375a175537173517531))).map Grid.toRows)
private def box27686_27_gram299_run0 : Option (Grid 12) := box27686_27_gram299_run0Rows.map Grid.ofRows
private theorem box27686_27_gram299_run0_eq : (box27686_27_gram298_left.bind (run row27686Orientation.signs 7 0x31a771a5a375a175537173517531)) = box27686_27_gram299_run0 := by decide +kernel

private theorem box27686_27_gram299_run : box27686_27_gram298_left.bind (run row27686Orientation.signs 7 0x31a771a5a375a175537173517531) = box27686_27_gram299_run0 :=
  box27686_27_gram299_run0_eq

def box27686_27_gram299 : Tree 12 := .close 7 0x31a771a5a375a175537173517531
private theorem box27686_27_gram299_checked : box27686_27_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram298_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram299_run (by decide +kernel)

private def box27686_27_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram298_right.bind (run row27686Orientation.signs 32 0xb793b753b5629740b3a9a9b8b7a8b2a852b6b375b26575a390a3b793a9739873b573a27382735273ba81b7815371874132a09740a9b8b3a8b198b39787a375a381a390a3a983b7839873a2739173a073ba815371a341403132a0a9409740b7a887a375a381a38493b193a2739073914387a1ba81a47153714371a351a031703132a09740))).map Grid.toRows)
private def box27686_27_gram300_run0 : Option (Grid 12) := box27686_27_gram300_run0Rows.map Grid.ofRows
private theorem box27686_27_gram300_run0_eq : (box27686_27_gram298_right.bind (run row27686Orientation.signs 32 0xb793b753b5629740b3a9a9b8b7a8b2a852b6b375b26575a390a3b793a9739873b573a27382735273ba81b7815371874132a09740a9b8b3a8b198b39787a375a381a390a3a983b7839873a2739173a073ba815371a341403132a0a9409740b7a887a375a381a38493b193a2739073914387a1ba81a47153714371a351a031703132a09740)) = box27686_27_gram300_run0 := by decide +kernel

private def box27686_27_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram300_run0.bind (run row27686Orientation.signs 32 0xb793b753b5629740b3a9a9b8b7a8b2a852b6b375b26575a390a3b793a9739873b573a27382735273ba81b7815371874132a09740a9b8b3a8b198b39787a375a381a390a3))).map Grid.toRows)
private def box27686_27_gram300_run32 : Option (Grid 12) := box27686_27_gram300_run32Rows.map Grid.ofRows
private theorem box27686_27_gram300_run32_eq : (box27686_27_gram300_run0.bind (run row27686Orientation.signs 32 0xb793b753b5629740b3a9a9b8b7a8b2a852b6b375b26575a390a3b793a9739873b573a27382735273ba81b7815371874132a09740a9b8b3a8b198b39787a375a381a390a3)) = box27686_27_gram300_run32 := by decide +kernel

private def box27686_27_gram300_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram300_run32.bind (run row27686Orientation.signs 2 0xb793b753))).map Grid.toRows)
private def box27686_27_gram300_run64 : Option (Grid 12) := box27686_27_gram300_run64Rows.map Grid.ofRows
private theorem box27686_27_gram300_run64_eq : (box27686_27_gram300_run32.bind (run row27686Orientation.signs 2 0xb793b753)) = box27686_27_gram300_run64 := by decide +kernel

private theorem box27686_27_gram300_run : box27686_27_gram298_right.bind (run row27686Orientation.signs 66 0xb793b753b5629740b3a9a9b8b7a8b2a852b6b375b26575a390a3b793a9739873b573a27382735273ba81b7815371874132a09740a9b8b3a8b198b39787a375a381a390a3a983b7839873a2739173a073ba815371a341403132a0a9409740b7a887a375a381a38493b193a2739073914387a1ba81a47153714371a351a031703132a09740) = box27686_27_gram300_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb793b753b5629740b3a9a9b8b7a8b2a852b6b375b26575a390a3b793a9739873b573a27382735273ba81b7815371874132a09740a9b8b3a8b198b39787a375a381a390a3a983b7839873a2739173a073ba815371a341403132a0a9409740b7a887a375a381a38493b193a2739073914387a1ba81a47153714371a351a031703132a09740 box27686_27_gram300_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb793b753b5629740b3a9a9b8b7a8b2a852b6b375b26575a390a3b793a9739873b573a27382735273ba81b7815371874132a09740a9b8b3a8b198b39787a375a381a390a3 box27686_27_gram300_run32_eq (box27686_27_gram300_run64_eq))

def box27686_27_gram300 : Tree 12 := .close 66 0xb793b753b5629740b3a9a9b8b7a8b2a852b6b375b26575a390a3b793a9739873b573a27382735273ba81b7815371874132a09740a9b8b3a8b198b39787a375a381a390a3a983b7839873a2739173a073ba815371a341403132a0a9409740b7a887a375a381a38493b193a2739073914387a1ba81a47153714371a351a031703132a09740
private theorem box27686_27_gram300_checked : box27686_27_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram298_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram300_run (by decide +kernel)

def box27686_27_gram298 : Tree 12 := .split 138 0x81a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a398739573a273ba8154715371a351a03132a0a940974087a375a381a390a370a3b193a2735371a351a031403132a0a940a9b8b3a8b39891a5437575a390a39573a273ba8154715371a351a03132a0a940a9b875a381a3b1939873a273ba815371a351a031403132a09740b3a8b39891a5437587a375a381a390a370a3b19398739573a2735371a351403132a0a9409740b3a8b39891a5437587a375a390a370a398739573a27354715371a351a03132a0a940974075a390a3a2735371a351a031403132a0437587a375a354715371a35175a370a35371a351a03175a35371a3513270a94075a3a9839173a4715371a051 1 7 (-129066113939666) box27686_27_gram299 box27686_27_gram300
private theorem box27686_27_gram298_checked : box27686_27_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram297_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram298_run box27686_27_gram298_left_eq box27686_27_gram298_right_eq box27686_27_gram299_checked box27686_27_gram300_checked

private def box27686_27_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram297_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_27_gram301_run0 : Option (Grid 12) := box27686_27_gram301_run0Rows.map Grid.ofRows
private theorem box27686_27_gram301_run0_eq : (box27686_27_gram297_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_27_gram301_run0 := by decide +kernel

private theorem box27686_27_gram301_run : box27686_27_gram297_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_27_gram301_run0 :=
  box27686_27_gram301_run0_eq

def box27686_27_gram301 : Tree 12 := .close 1 0xa031
private theorem box27686_27_gram301_checked : box27686_27_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram297_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram301_run (by decide +kernel)

def box27686_27_gram297 : Tree 12 := .split 3 0x507343717031 1 10 (175073129379815) box27686_27_gram298 box27686_27_gram301
private theorem box27686_27_gram297_checked : box27686_27_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram291_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram297_run box27686_27_gram297_left_eq box27686_27_gram297_right_eq box27686_27_gram298_checked box27686_27_gram301_checked

def box27686_27_gram291 : Tree 12 := .split 13 0x984080a38471a03187a381a3a341403187a184a1a47143719741 3 7 (8754010218727) box27686_27_gram292 box27686_27_gram297
private theorem box27686_27_gram291_checked : box27686_27_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram289_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram291_run box27686_27_gram291_left_eq box27686_27_gram291_right_eq box27686_27_gram292_checked box27686_27_gram297_checked

def box27686_27_gram289 : Tree 12 := .split 3 0x954175a381a3 1 7 (-139537192592443) box27686_27_gram290 box27686_27_gram291
private theorem box27686_27_gram289_checked : box27686_27_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram288_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram289_run box27686_27_gram289_left_eq box27686_27_gram289_right_eq box27686_27_gram290_checked box27686_27_gram291_checked

private def box27686_27_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram288_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_27_gram302_run0 : Option (Grid 12) := box27686_27_gram302_run0Rows.map Grid.ofRows
private theorem box27686_27_gram302_run0_eq : (box27686_27_gram288_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_27_gram302_run0 := by decide +kernel

private theorem box27686_27_gram302_run : box27686_27_gram288_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_27_gram302_run0 :=
  box27686_27_gram302_run0_eq

def box27686_27_gram302 : Tree 12 := .close 1 0xa031
private theorem box27686_27_gram302_checked : box27686_27_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram288_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram302_run (by decide +kernel)

def box27686_27_gram288 : Tree 12 := .split 0 0x0 1 10 (186368748198401) box27686_27_gram289 box27686_27_gram302
private theorem box27686_27_gram288_checked : box27686_27_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram274_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram288_run box27686_27_gram288_left_eq box27686_27_gram288_right_eq box27686_27_gram289_checked box27686_27_gram302_checked

def box27686_27_gram274 : Tree 12 := .split 2 0x43755471 3 7 (-3022811876381) box27686_27_gram275 box27686_27_gram288
private theorem box27686_27_gram274_checked : box27686_27_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram272_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram274_run box27686_27_gram274_left_eq box27686_27_gram274_right_eq box27686_27_gram275_checked box27686_27_gram288_checked

def box27686_27_gram272 : Tree 12 := .split 3 0x75a382a1a351 1 7 (-160479349897997) box27686_27_gram273 box27686_27_gram274
theorem box27686_27_gram272_checked : box27686_27_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram166_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram272_run box27686_27_gram272_left_eq box27686_27_gram272_right_eq box27686_27_gram273_checked box27686_27_gram274_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

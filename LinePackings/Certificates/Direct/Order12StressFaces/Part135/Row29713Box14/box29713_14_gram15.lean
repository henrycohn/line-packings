module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box14.Bounds

/-! # Gram checks for row 29713 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29713_14_gram15_run : box29713_14_gram13_right.bind (run row29713Orientation.signs 0 0x0) = box29713_14_gram13_right :=
  run_from_zero row29713Orientation.signs 0 box29713_14_gram13_right

private def box29713_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram13_right 0 0 5 10 (-62035597377896) false).map Grid.toRows)
private def box29713_14_gram15_left : Option (Grid 12) := box29713_14_gram15_leftRows.map Grid.ofRows
private theorem box29713_14_gram15_left_eq : splitChild? row29713Orientation.signs box29713_14_gram13_right 0 0 5 10 (-62035597377896) false = box29713_14_gram15_left := by decide +kernel

private def box29713_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram13_right 0 0 5 10 (-62035597377896) true).map Grid.toRows)
private def box29713_14_gram15_right : Option (Grid 12) := box29713_14_gram15_rightRows.map Grid.ofRows
private theorem box29713_14_gram15_right_eq : splitChild? row29713Orientation.signs box29713_14_gram13_right 0 0 5 10 (-62035597377896) true = box29713_14_gram15_right := by decide +kernel

private theorem box29713_14_gram16_run : box29713_14_gram15_left.bind (run row29713Orientation.signs 0 0x0) = box29713_14_gram15_left :=
  run_from_zero row29713Orientation.signs 0 box29713_14_gram15_left

private def box29713_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram15_left 0 0 1 10 (95074690371571) false).map Grid.toRows)
private def box29713_14_gram16_left : Option (Grid 12) := box29713_14_gram16_leftRows.map Grid.ofRows
private theorem box29713_14_gram16_left_eq : splitChild? row29713Orientation.signs box29713_14_gram15_left 0 0 1 10 (95074690371571) false = box29713_14_gram16_left := by decide +kernel

private def box29713_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram15_left 0 0 1 10 (95074690371571) true).map Grid.toRows)
private def box29713_14_gram16_right : Option (Grid 12) := box29713_14_gram16_rightRows.map Grid.ofRows
private theorem box29713_14_gram16_right_eq : splitChild? row29713Orientation.signs box29713_14_gram15_left 0 0 1 10 (95074690371571) true = box29713_14_gram16_right := by decide +kernel

private def box29713_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram16_left.bind (run row29713Orientation.signs 9 0x87a1a47040a1a470504140a1a831a03171a0))).map Grid.toRows)
private def box29713_14_gram17_run0 : Option (Grid 12) := box29713_14_gram17_run0Rows.map Grid.ofRows
private theorem box29713_14_gram17_run0_eq : (box29713_14_gram16_left.bind (run row29713Orientation.signs 9 0x87a1a47040a1a470504140a1a831a03171a0)) = box29713_14_gram17_run0 := by decide +kernel

private theorem box29713_14_gram17_run : box29713_14_gram16_left.bind (run row29713Orientation.signs 9 0x87a1a47040a1a470504140a1a831a03171a0) = box29713_14_gram17_run0 :=
  box29713_14_gram17_run0_eq

private def box29713_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram17_run0 0 0 5 10 (-78664214937489) false).map Grid.toRows)
private def box29713_14_gram17_left : Option (Grid 12) := box29713_14_gram17_leftRows.map Grid.ofRows
private theorem box29713_14_gram17_left_eq : splitChild? row29713Orientation.signs box29713_14_gram17_run0 0 0 5 10 (-78664214937489) false = box29713_14_gram17_left := by decide +kernel

private def box29713_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram17_run0 0 0 5 10 (-78664214937489) true).map Grid.toRows)
private def box29713_14_gram17_right : Option (Grid 12) := box29713_14_gram17_rightRows.map Grid.ofRows
private theorem box29713_14_gram17_right_eq : splitChild? row29713Orientation.signs box29713_14_gram17_run0 0 0 5 10 (-78664214937489) true = box29713_14_gram17_right := by decide +kernel

private def box29713_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram17_left.bind (run row29713Orientation.signs 3 0xb365b6a5b1a5))).map Grid.toRows)
private def box29713_14_gram18_run0 : Option (Grid 12) := box29713_14_gram18_run0Rows.map Grid.ofRows
private theorem box29713_14_gram18_run0_eq : (box29713_14_gram17_left.bind (run row29713Orientation.signs 3 0xb365b6a5b1a5)) = box29713_14_gram18_run0 := by decide +kernel

private theorem box29713_14_gram18_run : box29713_14_gram17_left.bind (run row29713Orientation.signs 3 0xb365b6a5b1a5) = box29713_14_gram18_run0 :=
  box29713_14_gram18_run0_eq

private def box29713_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram18_run0 0 0 1 10 (84681828448088) false).map Grid.toRows)
private def box29713_14_gram18_left : Option (Grid 12) := box29713_14_gram18_leftRows.map Grid.ofRows
private theorem box29713_14_gram18_left_eq : splitChild? row29713Orientation.signs box29713_14_gram18_run0 0 0 1 10 (84681828448088) false = box29713_14_gram18_left := by decide +kernel

private def box29713_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram18_run0 0 0 1 10 (84681828448088) true).map Grid.toRows)
private def box29713_14_gram18_right : Option (Grid 12) := box29713_14_gram18_rightRows.map Grid.ofRows
private theorem box29713_14_gram18_right_eq : splitChild? row29713Orientation.signs box29713_14_gram18_run0 0 0 1 10 (84681828448088) true = box29713_14_gram18_right := by decide +kernel

private def box29713_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram18_left.bind (run row29713Orientation.signs 32 0xa86585a485638672a8b153a1b891a541a47063ba83b9b3a9b8a6b6a576a5b3a5b1a581a4a8747082867280a140a1a891a541a931a470754076a581a4a87491a37082a9b1a8b187b180a140a1b891a891a931b7a076a0a470754060bab1a5b0a5b365a87491a3a9b187a153a1b0a150a140a1a451a03171a0))).map Grid.toRows)
private def box29713_14_gram19_run0 : Option (Grid 12) := box29713_14_gram19_run0Rows.map Grid.ofRows
private theorem box29713_14_gram19_run0_eq : (box29713_14_gram18_left.bind (run row29713Orientation.signs 32 0xa86585a485638672a8b153a1b891a541a47063ba83b9b3a9b8a6b6a576a5b3a5b1a581a4a8747082867280a140a1a891a541a931a470754076a581a4a87491a37082a9b1a8b187b180a140a1b891a891a931b7a076a0a470754060bab1a5b0a5b365a87491a3a9b187a153a1b0a150a140a1a451a03171a0)) = box29713_14_gram19_run0 := by decide +kernel

private def box29713_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram19_run0.bind (run row29713Orientation.signs 28 0xa86585a485638672a8b153a1b891a541a47063ba83b9b3a9b8a6b6a576a5b3a5b1a581a4a8747082867280a140a1a891a541a931a4707540))).map Grid.toRows)
private def box29713_14_gram19_run32 : Option (Grid 12) := box29713_14_gram19_run32Rows.map Grid.ofRows
private theorem box29713_14_gram19_run32_eq : (box29713_14_gram19_run0.bind (run row29713Orientation.signs 28 0xa86585a485638672a8b153a1b891a541a47063ba83b9b3a9b8a6b6a576a5b3a5b1a581a4a8747082867280a140a1a891a541a931a4707540)) = box29713_14_gram19_run32 := by decide +kernel

private theorem box29713_14_gram19_run : box29713_14_gram18_left.bind (run row29713Orientation.signs 60 0xa86585a485638672a8b153a1b891a541a47063ba83b9b3a9b8a6b6a576a5b3a5b1a581a4a8747082867280a140a1a891a541a931a470754076a581a4a87491a37082a9b1a8b187b180a140a1b891a891a931b7a076a0a470754060bab1a5b0a5b365a87491a3a9b187a153a1b0a150a140a1a451a03171a0) = box29713_14_gram19_run32 :=
  run_from_eq row29713Orientation.signs 32 28 0xa86585a485638672a8b153a1b891a541a47063ba83b9b3a9b8a6b6a576a5b3a5b1a581a4a8747082867280a140a1a891a541a931a470754076a581a4a87491a37082a9b1a8b187b180a140a1b891a891a931b7a076a0a470754060bab1a5b0a5b365a87491a3a9b187a153a1b0a150a140a1a451a03171a0 box29713_14_gram19_run0_eq (box29713_14_gram19_run32_eq)

def box29713_14_gram19 : Tree 12 := .close 60 0xa86585a485638672a8b153a1b891a541a47063ba83b9b3a9b8a6b6a576a5b3a5b1a581a4a8747082867280a140a1a891a541a931a470754076a581a4a87491a37082a9b1a8b187b180a140a1b891a891a931b7a076a0a470754060bab1a5b0a5b365a87491a3a9b187a153a1b0a150a140a1a451a03171a0
private theorem box29713_14_gram19_checked : box29713_14_gram19.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box29713_14_gram19_run (by decide +kernel)

private def box29713_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram18_right.bind (run row29713Orientation.signs 32 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a580a48174a864504370828672a8b187b143a180a1b891b7a0b4a071a0a470754064b576a580a4817450437082a8b187b143a1b891b7a0b4a071a0a4707540b8a680a4a8748174504370828672a8b187b143a180a140a1b891b7a071a0a47076a581a480a4a8747082a8b180a140a1b891a470754081a480a4a874708287b180a140a1b7a0a47080a4a8747082a8b187b180a140a1b891b7a0a47080a4a87491a3a9b1a8b187b1b0a140a1b89176a071a0a47060bab1a5b0a150a140a1a451a031))).map Grid.toRows)
private def box29713_14_gram20_run0 : Option (Grid 12) := box29713_14_gram20_run0Rows.map Grid.ofRows
private theorem box29713_14_gram20_run0_eq : (box29713_14_gram18_right.bind (run row29713Orientation.signs 32 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a580a48174a864504370828672a8b187b143a180a1b891b7a0b4a071a0a470754064b576a580a4817450437082a8b187b143a1b891b7a0b4a071a0a4707540b8a680a4a8748174504370828672a8b187b143a180a140a1b891b7a071a0a47076a581a480a4a8747082a8b180a140a1b891a470754081a480a4a874708287b180a140a1b7a0a47080a4a8747082a8b187b180a140a1b891b7a0a47080a4a87491a3a9b1a8b187b1b0a140a1b89176a071a0a47060bab1a5b0a150a140a1a451a031)) = box29713_14_gram20_run0 := by decide +kernel

private def box29713_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram20_run0.bind (run row29713Orientation.signs 32 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a580a48174a864504370828672a8b187b143a180a1b891b7a0b4a071a0a470754064b576a580a4817450437082a8b187b143a1b891b7a0b4a071a0a4707540b8a680a4a8748174504370828672a8b187b143a180a140a1b891b7a071a0a47076a581a480a4a8747082a8b180a140a1b891a470754081a480a4a874708287b180a1))).map Grid.toRows)
private def box29713_14_gram20_run32 : Option (Grid 12) := box29713_14_gram20_run32Rows.map Grid.ofRows
private theorem box29713_14_gram20_run32_eq : (box29713_14_gram20_run0.bind (run row29713Orientation.signs 32 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a580a48174a864504370828672a8b187b143a180a1b891b7a0b4a071a0a470754064b576a580a4817450437082a8b187b143a1b891b7a0b4a071a0a4707540b8a680a4a8748174504370828672a8b187b143a180a140a1b891b7a071a0a47076a581a480a4a8747082a8b180a140a1b891a470754081a480a4a874708287b180a1)) = box29713_14_gram20_run32 := by decide +kernel

private def box29713_14_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram20_run32.bind (run row29713Orientation.signs 32 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a580a48174a864504370828672a8b187b143a180a1b891b7a0b4a071a0a470754064b576a580a4817450437082a8b187b143a1b891b7a0b4a071a0a4707540b8a6))).map Grid.toRows)
private def box29713_14_gram20_run64 : Option (Grid 12) := box29713_14_gram20_run64Rows.map Grid.ofRows
private theorem box29713_14_gram20_run64_eq : (box29713_14_gram20_run32.bind (run row29713Orientation.signs 32 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a580a48174a864504370828672a8b187b143a180a1b891b7a0b4a071a0a470754064b576a580a4817450437082a8b187b143a1b891b7a0b4a071a0a4707540b8a6)) = box29713_14_gram20_run64 := by decide +kernel

private def box29713_14_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram20_run64.bind (run row29713Orientation.signs 32 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a5))).map Grid.toRows)
private def box29713_14_gram20_run96 : Option (Grid 12) := box29713_14_gram20_run96Rows.map Grid.ofRows
private theorem box29713_14_gram20_run96_eq : (box29713_14_gram20_run64.bind (run row29713Orientation.signs 32 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a5)) = box29713_14_gram20_run96 := by decide +kernel

private def box29713_14_gram20_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram20_run96.bind (run row29713Orientation.signs 7 0xb8a685a676a5b1a58174a8647082))).map Grid.toRows)
private def box29713_14_gram20_run128 : Option (Grid 12) := box29713_14_gram20_run128Rows.map Grid.ofRows
private theorem box29713_14_gram20_run128_eq : (box29713_14_gram20_run96.bind (run row29713Orientation.signs 7 0xb8a685a676a5b1a58174a8647082)) = box29713_14_gram20_run128 := by decide +kernel

private theorem box29713_14_gram20_run : box29713_14_gram18_right.bind (run row29713Orientation.signs 135 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a580a48174a864504370828672a8b187b143a180a1b891b7a0b4a071a0a470754064b576a580a4817450437082a8b187b143a1b891b7a0b4a071a0a4707540b8a680a4a8748174504370828672a8b187b143a180a140a1b891b7a071a0a47076a581a480a4a8747082a8b180a140a1b891a470754081a480a4a874708287b180a140a1b7a0a47080a4a8747082a8b187b180a140a1b891b7a0a47080a4a87491a3a9b1a8b187b1b0a140a1b89176a071a0a47060bab1a5b0a150a140a1a451a031) = box29713_14_gram20_run128 :=
  run_from_eq row29713Orientation.signs 32 103 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a580a48174a864504370828672a8b187b143a180a1b891b7a0b4a071a0a470754064b576a580a4817450437082a8b187b143a1b891b7a0b4a071a0a4707540b8a680a4a8748174504370828672a8b187b143a180a140a1b891b7a071a0a47076a581a480a4a8747082a8b180a140a1b891a470754081a480a4a874708287b180a140a1b7a0a47080a4a8747082a8b187b180a140a1b891b7a0a47080a4a87491a3a9b1a8b187b1b0a140a1b89176a071a0a47060bab1a5b0a150a140a1a451a031 box29713_14_gram20_run0_eq (run_from_eq row29713Orientation.signs 32 71 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a580a48174a864504370828672a8b187b143a180a1b891b7a0b4a071a0a470754064b576a580a4817450437082a8b187b143a1b891b7a0b4a071a0a4707540b8a680a4a8748174504370828672a8b187b143a180a140a1b891b7a071a0a47076a581a480a4a8747082a8b180a140a1b891a470754081a480a4a874708287b180a1 box29713_14_gram20_run32_eq (run_from_eq row29713Orientation.signs 32 39 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a580a48174a864504370828672a8b187b143a180a1b891b7a0b4a071a0a470754064b576a580a4817450437082a8b187b143a1b891b7a0b4a071a0a4707540b8a6 box29713_14_gram20_run64_eq (run_from_eq row29713Orientation.signs 32 7 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a5 box29713_14_gram20_run96_eq (box29713_14_gram20_run128_eq))))

private def box29713_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram20_run128 0 0 5 10 (-87490219699630) false).map Grid.toRows)
private def box29713_14_gram20_left : Option (Grid 12) := box29713_14_gram20_leftRows.map Grid.ofRows
private theorem box29713_14_gram20_left_eq : splitChild? row29713Orientation.signs box29713_14_gram20_run128 0 0 5 10 (-87490219699630) false = box29713_14_gram20_left := by decide +kernel

private def box29713_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram20_run128 0 0 5 10 (-87490219699630) true).map Grid.toRows)
private def box29713_14_gram20_right : Option (Grid 12) := box29713_14_gram20_rightRows.map Grid.ofRows
private theorem box29713_14_gram20_right_eq : splitChild? row29713Orientation.signs box29713_14_gram20_run128 0 0 5 10 (-87490219699630) true = box29713_14_gram20_right := by decide +kernel

private def box29713_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram20_left.bind (run row29713Orientation.signs 7 0x806286b1b89160bab6a5b1a561a5))).map Grid.toRows)
private def box29713_14_gram21_run0 : Option (Grid 12) := box29713_14_gram21_run0Rows.map Grid.ofRows
private theorem box29713_14_gram21_run0_eq : (box29713_14_gram20_left.bind (run row29713Orientation.signs 7 0x806286b1b89160bab6a5b1a561a5)) = box29713_14_gram21_run0 := by decide +kernel

private theorem box29713_14_gram21_run : box29713_14_gram20_left.bind (run row29713Orientation.signs 7 0x806286b1b89160bab6a5b1a561a5) = box29713_14_gram21_run0 :=
  box29713_14_gram21_run0_eq

def box29713_14_gram21 : Tree 12 := .close 7 0x806286b1b89160bab6a5b1a561a5
private theorem box29713_14_gram21_checked : box29713_14_gram21.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box29713_14_gram21_run (by decide +kernel)

private def box29713_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram20_right.bind (run row29713Orientation.signs 19 0xa83183b981b9b8a686b5b8a5b6a5b3a5b1a585a481a4a8748672a8b153a1b891a451a541a470))).map Grid.toRows)
private def box29713_14_gram22_run0 : Option (Grid 12) := box29713_14_gram22_run0Rows.map Grid.ofRows
private theorem box29713_14_gram22_run0_eq : (box29713_14_gram20_right.bind (run row29713Orientation.signs 19 0xa83183b981b9b8a686b5b8a5b6a5b3a5b1a585a481a4a8748672a8b153a1b891a451a541a470)) = box29713_14_gram22_run0 := by decide +kernel

private theorem box29713_14_gram22_run : box29713_14_gram20_right.bind (run row29713Orientation.signs 19 0xa83183b981b9b8a686b5b8a5b6a5b3a5b1a585a481a4a8748672a8b153a1b891a451a541a470) = box29713_14_gram22_run0 :=
  box29713_14_gram22_run0_eq

def box29713_14_gram22 : Tree 12 := .close 19 0xa83183b981b9b8a686b5b8a5b6a5b3a5b1a585a481a4a8748672a8b153a1b891a451a541a470
private theorem box29713_14_gram22_checked : box29713_14_gram22.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box29713_14_gram22_run (by decide +kernel)

def box29713_14_gram20 : Tree 12 := .split 135 0xb8a685a676a5b1a58174a86470828672a8b187a180a1b891a54171a0a470754064b576a5b1a580a48174a864504370828672a8b187b143a180a1b891a541b7a0b4a071a0a4707540b8a664b576a580a48174a864504370828672a8b187b143a180a1b891b7a0b4a071a0a470754064b576a580a4817450437082a8b187b143a1b891b7a0b4a071a0a4707540b8a680a4a8748174504370828672a8b187b143a180a140a1b891b7a071a0a47076a581a480a4a8747082a8b180a140a1b891a470754081a480a4a874708287b180a140a1b7a0a47080a4a8747082a8b187b180a140a1b891b7a0a47080a4a87491a3a9b1a8b187b1b0a140a1b89176a071a0a47060bab1a5b0a150a140a1a451a031 5 10 (-87490219699630) box29713_14_gram21 box29713_14_gram22
private theorem box29713_14_gram20_checked : box29713_14_gram20.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box29713_14_gram20_run box29713_14_gram20_left_eq box29713_14_gram20_right_eq box29713_14_gram21_checked box29713_14_gram22_checked

def box29713_14_gram18 : Tree 12 := .split 3 0xb365b6a5b1a5 1 10 (84681828448088) box29713_14_gram19 box29713_14_gram20
private theorem box29713_14_gram18_checked : box29713_14_gram18.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box29713_14_gram18_run box29713_14_gram18_left_eq box29713_14_gram18_right_eq box29713_14_gram19_checked box29713_14_gram20_checked

private def box29713_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram17_right.bind (run row29713Orientation.signs 26 0x41a5a470708280a140a1a47081a4a874708280a140a1a47081a4a874708287b180a140a1b891a470b1a571a4a874a86440a1a451))).map Grid.toRows)
private def box29713_14_gram23_run0 : Option (Grid 12) := box29713_14_gram23_run0Rows.map Grid.ofRows
private theorem box29713_14_gram23_run0_eq : (box29713_14_gram17_right.bind (run row29713Orientation.signs 26 0x41a5a470708280a140a1a47081a4a874708280a140a1a47081a4a874708287b180a140a1b891a470b1a571a4a874a86440a1a451)) = box29713_14_gram23_run0 := by decide +kernel

private theorem box29713_14_gram23_run : box29713_14_gram17_right.bind (run row29713Orientation.signs 26 0x41a5a470708280a140a1a47081a4a874708280a140a1a47081a4a874708287b180a140a1b891a470b1a571a4a874a86440a1a451) = box29713_14_gram23_run0 :=
  box29713_14_gram23_run0_eq

def box29713_14_gram23 : Tree 12 := .close 26 0x41a5a470708280a140a1a47081a4a874708280a140a1a47081a4a874708287b180a140a1b891a470b1a571a4a874a86440a1a451
private theorem box29713_14_gram23_checked : box29713_14_gram23.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box29713_14_gram23_run (by decide +kernel)

def box29713_14_gram17 : Tree 12 := .split 9 0x87a1a47040a1a470504140a1a831a03171a0 5 10 (-78664214937489) box29713_14_gram18 box29713_14_gram23
private theorem box29713_14_gram17_checked : box29713_14_gram17.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box29713_14_gram17_run box29713_14_gram17_left_eq box29713_14_gram17_right_eq box29713_14_gram18_checked box29713_14_gram23_checked

private def box29713_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram16_right.bind (run row29713Orientation.signs 2 0x872171a0))).map Grid.toRows)
private def box29713_14_gram24_run0 : Option (Grid 12) := box29713_14_gram24_run0Rows.map Grid.ofRows
private theorem box29713_14_gram24_run0_eq : (box29713_14_gram16_right.bind (run row29713Orientation.signs 2 0x872171a0)) = box29713_14_gram24_run0 := by decide +kernel

private theorem box29713_14_gram24_run : box29713_14_gram16_right.bind (run row29713Orientation.signs 2 0x872171a0) = box29713_14_gram24_run0 :=
  box29713_14_gram24_run0_eq

private def box29713_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram24_run0 0 0 5 10 (-78664214937489) false).map Grid.toRows)
private def box29713_14_gram24_left : Option (Grid 12) := box29713_14_gram24_leftRows.map Grid.ofRows
private theorem box29713_14_gram24_left_eq : splitChild? row29713Orientation.signs box29713_14_gram24_run0 0 0 5 10 (-78664214937489) false = box29713_14_gram24_left := by decide +kernel

private def box29713_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram24_run0 0 0 5 10 (-78664214937489) true).map Grid.toRows)
private def box29713_14_gram24_right : Option (Grid 12) := box29713_14_gram24_rightRows.map Grid.ofRows
private theorem box29713_14_gram24_right_eq : splitChild? row29713Orientation.signs box29713_14_gram24_run0 0 0 5 10 (-78664214937489) true = box29713_14_gram24_right := by decide +kernel

private def box29713_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram24_left.bind (run row29713Orientation.signs 2 0x50a7b6a5))).map Grid.toRows)
private def box29713_14_gram25_run0 : Option (Grid 12) := box29713_14_gram25_run0Rows.map Grid.ofRows
private theorem box29713_14_gram25_run0_eq : (box29713_14_gram24_left.bind (run row29713Orientation.signs 2 0x50a7b6a5)) = box29713_14_gram25_run0 := by decide +kernel

private theorem box29713_14_gram25_run : box29713_14_gram24_left.bind (run row29713Orientation.signs 2 0x50a7b6a5) = box29713_14_gram25_run0 :=
  box29713_14_gram25_run0_eq

private def box29713_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram25_run0 0 0 1 10 (105467552295054) false).map Grid.toRows)
private def box29713_14_gram25_left : Option (Grid 12) := box29713_14_gram25_leftRows.map Grid.ofRows
private theorem box29713_14_gram25_left_eq : splitChild? row29713Orientation.signs box29713_14_gram25_run0 0 0 1 10 (105467552295054) false = box29713_14_gram25_left := by decide +kernel

private def box29713_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram25_run0 0 0 1 10 (105467552295054) true).map Grid.toRows)
private def box29713_14_gram25_right : Option (Grid 12) := box29713_14_gram25_rightRows.map Grid.ofRows
private theorem box29713_14_gram25_right_eq : splitChild? row29713Orientation.signs box29713_14_gram25_run0 0 0 1 10 (105467552295054) true = box29713_14_gram25_right := by decide +kernel

private def box29713_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram25_left.bind (run row29713Orientation.signs 20 0x87a1a87464b5a864b4a071a0a47064b5706276a0b4a0b3a060bab0a55041b0a150a140a1a451a031))).map Grid.toRows)
private def box29713_14_gram26_run0 : Option (Grid 12) := box29713_14_gram26_run0Rows.map Grid.ofRows
private theorem box29713_14_gram26_run0_eq : (box29713_14_gram25_left.bind (run row29713Orientation.signs 20 0x87a1a87464b5a864b4a071a0a47064b5706276a0b4a0b3a060bab0a55041b0a150a140a1a451a031)) = box29713_14_gram26_run0 := by decide +kernel

private theorem box29713_14_gram26_run : box29713_14_gram25_left.bind (run row29713Orientation.signs 20 0x87a1a87464b5a864b4a071a0a47064b5706276a0b4a0b3a060bab0a55041b0a150a140a1a451a031) = box29713_14_gram26_run0 :=
  box29713_14_gram26_run0_eq

private def box29713_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram26_run0 0 0 5 10 (-86978523717285) false).map Grid.toRows)
private def box29713_14_gram26_left : Option (Grid 12) := box29713_14_gram26_leftRows.map Grid.ofRows
private theorem box29713_14_gram26_left_eq : splitChild? row29713Orientation.signs box29713_14_gram26_run0 0 0 5 10 (-86978523717285) false = box29713_14_gram26_left := by decide +kernel

private def box29713_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram26_run0 0 0 5 10 (-86978523717285) true).map Grid.toRows)
private def box29713_14_gram26_right : Option (Grid 12) := box29713_14_gram26_rightRows.map Grid.ofRows
private theorem box29713_14_gram26_right_eq : splitChild? row29713Orientation.signs box29713_14_gram26_run0 0 0 5 10 (-86978523717285) true = box29713_14_gram26_right := by decide +kernel

private def box29713_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram26_left.bind (run row29713Orientation.signs 32 0x86434351534163ba53ba83b9b398b8a64396948664b5b4a5b3a59684a86483649463a843867296b187a143a1b89196815341a831a47083b964b5b4a561a48164b1548672706296b187a143a1b861b4a0a47063ba76a5b3a561a4a86481648672706287a1534176a075a060ba64b5b6a576a5b4a571a561a5b0a561a4a87443a150a1a451))).map Grid.toRows)
private def box29713_14_gram27_run0 : Option (Grid 12) := box29713_14_gram27_run0Rows.map Grid.ofRows
private theorem box29713_14_gram27_run0_eq : (box29713_14_gram26_left.bind (run row29713Orientation.signs 32 0x86434351534163ba53ba83b9b398b8a64396948664b5b4a5b3a59684a86483649463a843867296b187a143a1b89196815341a831a47083b964b5b4a561a48164b1548672706296b187a143a1b861b4a0a47063ba76a5b3a561a4a86481648672706287a1534176a075a060ba64b5b6a576a5b4a571a561a5b0a561a4a87443a150a1a451)) = box29713_14_gram27_run0 := by decide +kernel

private def box29713_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram27_run0.bind (run row29713Orientation.signs 32 0x86434351534163ba53ba83b9b398b8a64396948664b5b4a5b3a59684a86483649463a843867296b187a143a1b89196815341a831a47083b964b5b4a561a48164b1548672))).map Grid.toRows)
private def box29713_14_gram27_run32 : Option (Grid 12) := box29713_14_gram27_run32Rows.map Grid.ofRows
private theorem box29713_14_gram27_run32_eq : (box29713_14_gram27_run0.bind (run row29713Orientation.signs 32 0x86434351534163ba53ba83b9b398b8a64396948664b5b4a5b3a59684a86483649463a843867296b187a143a1b89196815341a831a47083b964b5b4a561a48164b1548672)) = box29713_14_gram27_run32 := by decide +kernel

private def box29713_14_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram27_run32.bind (run row29713Orientation.signs 2 0x86434351))).map Grid.toRows)
private def box29713_14_gram27_run64 : Option (Grid 12) := box29713_14_gram27_run64Rows.map Grid.ofRows
private theorem box29713_14_gram27_run64_eq : (box29713_14_gram27_run32.bind (run row29713Orientation.signs 2 0x86434351)) = box29713_14_gram27_run64 := by decide +kernel

private theorem box29713_14_gram27_run : box29713_14_gram26_left.bind (run row29713Orientation.signs 66 0x86434351534163ba53ba83b9b398b8a64396948664b5b4a5b3a59684a86483649463a843867296b187a143a1b89196815341a831a47083b964b5b4a561a48164b1548672706296b187a143a1b861b4a0a47063ba76a5b3a561a4a86481648672706287a1534176a075a060ba64b5b6a576a5b4a571a561a5b0a561a4a87443a150a1a451) = box29713_14_gram27_run64 :=
  run_from_eq row29713Orientation.signs 32 34 0x86434351534163ba53ba83b9b398b8a64396948664b5b4a5b3a59684a86483649463a843867296b187a143a1b89196815341a831a47083b964b5b4a561a48164b1548672706296b187a143a1b861b4a0a47063ba76a5b3a561a4a86481648672706287a1534176a075a060ba64b5b6a576a5b4a571a561a5b0a561a4a87443a150a1a451 box29713_14_gram27_run0_eq (run_from_eq row29713Orientation.signs 32 2 0x86434351534163ba53ba83b9b398b8a64396948664b5b4a5b3a59684a86483649463a843867296b187a143a1b89196815341a831a47083b964b5b4a561a48164b1548672 box29713_14_gram27_run32_eq (box29713_14_gram27_run64_eq))

def box29713_14_gram27 : Tree 12 := .close 66 0x86434351534163ba53ba83b9b398b8a64396948664b5b4a5b3a59684a86483649463a843867296b187a143a1b89196815341a831a47083b964b5b4a561a48164b1548672706296b187a143a1b861b4a0a47063ba76a5b3a561a4a86481648672706287a1534176a075a060ba64b5b6a576a5b4a571a561a5b0a561a4a87443a150a1a451
private theorem box29713_14_gram27_checked : box29713_14_gram27.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box29713_14_gram27_run (by decide +kernel)

private def box29713_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram26_right.bind (run row29713Orientation.signs 32 0x8654648385638653854343a15341a47063ba83b9b398b8a64396948686b564b5b4a5b4859684a864836485639463854386727062a8b196b143a1b8919681b861a47083b9b8a664b576a5b4a561a5a8748174836491a3856386727062a9b1a8b187b196b143a1b891b7a0b4a071a0a470754061ba76a5b1a57062b1a0754063ba60ba64b5b6a576a5b4a5b3a5b0a553a150a140a1a451))).map Grid.toRows)
private def box29713_14_gram28_run0 : Option (Grid 12) := box29713_14_gram28_run0Rows.map Grid.ofRows
private theorem box29713_14_gram28_run0_eq : (box29713_14_gram26_right.bind (run row29713Orientation.signs 32 0x8654648385638653854343a15341a47063ba83b9b398b8a64396948686b564b5b4a5b4859684a864836485639463854386727062a8b196b143a1b8919681b861a47083b9b8a664b576a5b4a561a5a8748174836491a3856386727062a9b1a8b187b196b143a1b891b7a0b4a071a0a470754061ba76a5b1a57062b1a0754063ba60ba64b5b6a576a5b4a5b3a5b0a553a150a140a1a451)) = box29713_14_gram28_run0 := by decide +kernel

private def box29713_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram28_run0.bind (run row29713Orientation.signs 32 0x8654648385638653854343a15341a47063ba83b9b398b8a64396948686b564b5b4a5b4859684a864836485639463854386727062a8b196b143a1b8919681b861a47083b9b8a664b576a5b4a561a5a8748174836491a3))).map Grid.toRows)
private def box29713_14_gram28_run32 : Option (Grid 12) := box29713_14_gram28_run32Rows.map Grid.ofRows
private theorem box29713_14_gram28_run32_eq : (box29713_14_gram28_run0.bind (run row29713Orientation.signs 32 0x8654648385638653854343a15341a47063ba83b9b398b8a64396948686b564b5b4a5b4859684a864836485639463854386727062a8b196b143a1b8919681b861a47083b9b8a664b576a5b4a561a5a8748174836491a3)) = box29713_14_gram28_run32 := by decide +kernel

private def box29713_14_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram28_run32.bind (run row29713Orientation.signs 11 0x8654648385638653854343a15341a47063ba83b9b398))).map Grid.toRows)
private def box29713_14_gram28_run64 : Option (Grid 12) := box29713_14_gram28_run64Rows.map Grid.ofRows
private theorem box29713_14_gram28_run64_eq : (box29713_14_gram28_run32.bind (run row29713Orientation.signs 11 0x8654648385638653854343a15341a47063ba83b9b398)) = box29713_14_gram28_run64 := by decide +kernel

private theorem box29713_14_gram28_run : box29713_14_gram26_right.bind (run row29713Orientation.signs 75 0x8654648385638653854343a15341a47063ba83b9b398b8a64396948686b564b5b4a5b4859684a864836485639463854386727062a8b196b143a1b8919681b861a47083b9b8a664b576a5b4a561a5a8748174836491a3856386727062a9b1a8b187b196b143a1b891b7a0b4a071a0a470754061ba76a5b1a57062b1a0754063ba60ba64b5b6a576a5b4a5b3a5b0a553a150a140a1a451) = box29713_14_gram28_run64 :=
  run_from_eq row29713Orientation.signs 32 43 0x8654648385638653854343a15341a47063ba83b9b398b8a64396948686b564b5b4a5b4859684a864836485639463854386727062a8b196b143a1b8919681b861a47083b9b8a664b576a5b4a561a5a8748174836491a3856386727062a9b1a8b187b196b143a1b891b7a0b4a071a0a470754061ba76a5b1a57062b1a0754063ba60ba64b5b6a576a5b4a5b3a5b0a553a150a140a1a451 box29713_14_gram28_run0_eq (run_from_eq row29713Orientation.signs 32 11 0x8654648385638653854343a15341a47063ba83b9b398b8a64396948686b564b5b4a5b4859684a864836485639463854386727062a8b196b143a1b8919681b861a47083b9b8a664b576a5b4a561a5a8748174836491a3 box29713_14_gram28_run32_eq (box29713_14_gram28_run64_eq))

def box29713_14_gram28 : Tree 12 := .close 75 0x8654648385638653854343a15341a47063ba83b9b398b8a64396948686b564b5b4a5b4859684a864836485639463854386727062a8b196b143a1b8919681b861a47083b9b8a664b576a5b4a561a5a8748174836491a3856386727062a9b1a8b187b196b143a1b891b7a0b4a071a0a470754061ba76a5b1a57062b1a0754063ba60ba64b5b6a576a5b4a5b3a5b0a553a150a140a1a451
private theorem box29713_14_gram28_checked : box29713_14_gram28.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box29713_14_gram28_run (by decide +kernel)

def box29713_14_gram26 : Tree 12 := .split 20 0x87a1a87464b5a864b4a071a0a47064b5706276a0b4a0b3a060bab0a55041b0a150a140a1a451a031 5 10 (-86978523717285) box29713_14_gram27 box29713_14_gram28
private theorem box29713_14_gram26_checked : box29713_14_gram26.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box29713_14_gram26_run box29713_14_gram26_left_eq box29713_14_gram26_right_eq box29713_14_gram27_checked box29713_14_gram28_checked

private def box29713_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram25_right.bind (run row29713Orientation.signs 31 0x87a1817487a18174a86487a171a0531064b5a8748174706296b187a1504176a075a0b4a071a060ba71a5b0a5b065a874604343a1b0a150a140a1a451a031))).map Grid.toRows)
private def box29713_14_gram29_run0 : Option (Grid 12) := box29713_14_gram29_run0Rows.map Grid.ofRows
private theorem box29713_14_gram29_run0_eq : (box29713_14_gram25_right.bind (run row29713Orientation.signs 31 0x87a1817487a18174a86487a171a0531064b5a8748174706296b187a1504176a075a0b4a071a060ba71a5b0a5b065a874604343a1b0a150a140a1a451a031)) = box29713_14_gram29_run0 := by decide +kernel

private theorem box29713_14_gram29_run : box29713_14_gram25_right.bind (run row29713Orientation.signs 31 0x87a1817487a18174a86487a171a0531064b5a8748174706296b187a1504176a075a0b4a071a060ba71a5b0a5b065a874604343a1b0a150a140a1a451a031) = box29713_14_gram29_run0 :=
  box29713_14_gram29_run0_eq

private def box29713_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram29_run0 0 0 5 10 (-86978523717285) false).map Grid.toRows)
private def box29713_14_gram29_left : Option (Grid 12) := box29713_14_gram29_leftRows.map Grid.ofRows
private theorem box29713_14_gram29_left_eq : splitChild? row29713Orientation.signs box29713_14_gram29_run0 0 0 5 10 (-86978523717285) false = box29713_14_gram29_left := by decide +kernel

private def box29713_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram29_run0 0 0 5 10 (-86978523717285) true).map Grid.toRows)
private def box29713_14_gram29_right : Option (Grid 12) := box29713_14_gram29_rightRows.map Grid.ofRows
private theorem box29713_14_gram29_right_eq : splitChild? row29713Orientation.signs box29713_14_gram29_run0 0 0 5 10 (-86978523717285) true = box29713_14_gram29_right := by decide +kernel

private def box29713_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram29_left.bind (run row29713Orientation.signs 20 0xb39696849463867296b187a1968163ba64b5b6a576a5b4a5b3a571a561a5b36553a443a1a45175a0))).map Grid.toRows)
private def box29713_14_gram30_run0 : Option (Grid 12) := box29713_14_gram30_run0Rows.map Grid.ofRows
private theorem box29713_14_gram30_run0_eq : (box29713_14_gram29_left.bind (run row29713Orientation.signs 20 0xb39696849463867296b187a1968163ba64b5b6a576a5b4a5b3a571a561a5b36553a443a1a45175a0)) = box29713_14_gram30_run0 := by decide +kernel

private theorem box29713_14_gram30_run : box29713_14_gram29_left.bind (run row29713Orientation.signs 20 0xb39696849463867296b187a1968163ba64b5b6a576a5b4a5b3a571a561a5b36553a443a1a45175a0) = box29713_14_gram30_run0 :=
  box29713_14_gram30_run0_eq

def box29713_14_gram30 : Tree 12 := .close 20 0xb39696849463867296b187a1968163ba64b5b6a576a5b4a5b3a571a561a5b36553a443a1a45175a0
private theorem box29713_14_gram30_checked : box29713_14_gram30.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box29713_14_gram30_run (by decide +kernel)

private def box29713_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram29_right.bind (run row29713Orientation.signs 32 0x41656483618343a1a47063ba83b9b398b3a5817483648672706287a1b8915381b861a83163ba83b961a8b39885a664b576a5b4a58174a8648364854387a143a1b891b8617541a83171a0a47083b961a885a643868174a8648364b154a84387438672706287a1b861a83183b964b576a5b4a581748364867287a173a143a1b861754171a0a47063bab3a5a864b3648672706260ba64b5b6a576a5b4a561a5b0a5))).map Grid.toRows)
private def box29713_14_gram31_run0 : Option (Grid 12) := box29713_14_gram31_run0Rows.map Grid.ofRows
private theorem box29713_14_gram31_run0_eq : (box29713_14_gram29_right.bind (run row29713Orientation.signs 32 0x41656483618343a1a47063ba83b9b398b3a5817483648672706287a1b8915381b861a83163ba83b961a8b39885a664b576a5b4a58174a8648364854387a143a1b891b8617541a83171a0a47083b961a885a643868174a8648364b154a84387438672706287a1b861a83183b964b576a5b4a581748364867287a173a143a1b861754171a0a47063bab3a5a864b3648672706260ba64b5b6a576a5b4a561a5b0a5)) = box29713_14_gram31_run0 := by decide +kernel

private def box29713_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram31_run0.bind (run row29713Orientation.signs 32 0x41656483618343a1a47063ba83b9b398b3a5817483648672706287a1b8915381b861a83163ba83b961a8b39885a664b576a5b4a58174a8648364854387a143a1b891b8617541a83171a0a47083b961a885a643868174a8648364b154a8438743))).map Grid.toRows)
private def box29713_14_gram31_run32 : Option (Grid 12) := box29713_14_gram31_run32Rows.map Grid.ofRows
private theorem box29713_14_gram31_run32_eq : (box29713_14_gram31_run0.bind (run row29713Orientation.signs 32 0x41656483618343a1a47063ba83b9b398b3a5817483648672706287a1b8915381b861a83163ba83b961a8b39885a664b576a5b4a58174a8648364854387a143a1b891b8617541a83171a0a47083b961a885a643868174a8648364b154a8438743)) = box29713_14_gram31_run32 := by decide +kernel

private def box29713_14_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram31_run32.bind (run row29713Orientation.signs 16 0x41656483618343a1a47063ba83b9b398b3a5817483648672706287a1b8915381))).map Grid.toRows)
private def box29713_14_gram31_run64 : Option (Grid 12) := box29713_14_gram31_run64Rows.map Grid.ofRows
private theorem box29713_14_gram31_run64_eq : (box29713_14_gram31_run32.bind (run row29713Orientation.signs 16 0x41656483618343a1a47063ba83b9b398b3a5817483648672706287a1b8915381)) = box29713_14_gram31_run64 := by decide +kernel

private theorem box29713_14_gram31_run : box29713_14_gram29_right.bind (run row29713Orientation.signs 80 0x41656483618343a1a47063ba83b9b398b3a5817483648672706287a1b8915381b861a83163ba83b961a8b39885a664b576a5b4a58174a8648364854387a143a1b891b8617541a83171a0a47083b961a885a643868174a8648364b154a84387438672706287a1b861a83183b964b576a5b4a581748364867287a173a143a1b861754171a0a47063bab3a5a864b3648672706260ba64b5b6a576a5b4a561a5b0a5) = box29713_14_gram31_run64 :=
  run_from_eq row29713Orientation.signs 32 48 0x41656483618343a1a47063ba83b9b398b3a5817483648672706287a1b8915381b861a83163ba83b961a8b39885a664b576a5b4a58174a8648364854387a143a1b891b8617541a83171a0a47083b961a885a643868174a8648364b154a84387438672706287a1b861a83183b964b576a5b4a581748364867287a173a143a1b861754171a0a47063bab3a5a864b3648672706260ba64b5b6a576a5b4a561a5b0a5 box29713_14_gram31_run0_eq (run_from_eq row29713Orientation.signs 32 16 0x41656483618343a1a47063ba83b9b398b3a5817483648672706287a1b8915381b861a83163ba83b961a8b39885a664b576a5b4a58174a8648364854387a143a1b891b8617541a83171a0a47083b961a885a643868174a8648364b154a8438743 box29713_14_gram31_run32_eq (box29713_14_gram31_run64_eq))

def box29713_14_gram31 : Tree 12 := .close 80 0x41656483618343a1a47063ba83b9b398b3a5817483648672706287a1b8915381b861a83163ba83b961a8b39885a664b576a5b4a58174a8648364854387a143a1b891b8617541a83171a0a47083b961a885a643868174a8648364b154a84387438672706287a1b861a83183b964b576a5b4a581748364867287a173a143a1b861754171a0a47063bab3a5a864b3648672706260ba64b5b6a576a5b4a561a5b0a5
private theorem box29713_14_gram31_checked : box29713_14_gram31.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box29713_14_gram31_run (by decide +kernel)

def box29713_14_gram29 : Tree 12 := .split 31 0x87a1817487a18174a86487a171a0531064b5a8748174706296b187a1504176a075a0b4a071a060ba71a5b0a5b065a874604343a1b0a150a140a1a451a031 5 10 (-86978523717285) box29713_14_gram30 box29713_14_gram31
private theorem box29713_14_gram29_checked : box29713_14_gram29.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box29713_14_gram29_run box29713_14_gram29_left_eq box29713_14_gram29_right_eq box29713_14_gram30_checked box29713_14_gram31_checked

def box29713_14_gram25 : Tree 12 := .split 2 0x50a7b6a5 1 10 (105467552295054) box29713_14_gram26 box29713_14_gram29
private theorem box29713_14_gram25_checked : box29713_14_gram25.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box29713_14_gram25_run box29713_14_gram25_left_eq box29713_14_gram25_right_eq box29713_14_gram26_checked box29713_14_gram29_checked

private def box29713_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram24_right.bind (run row29713Orientation.signs 2 0xb6a576a5))).map Grid.toRows)
private def box29713_14_gram32_run0 : Option (Grid 12) := box29713_14_gram32_run0Rows.map Grid.ofRows
private theorem box29713_14_gram32_run0_eq : (box29713_14_gram24_right.bind (run row29713Orientation.signs 2 0xb6a576a5)) = box29713_14_gram32_run0 := by decide +kernel

private theorem box29713_14_gram32_run : box29713_14_gram24_right.bind (run row29713Orientation.signs 2 0xb6a576a5) = box29713_14_gram32_run0 :=
  box29713_14_gram32_run0_eq

private def box29713_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram32_run0 0 0 1 10 (105467552295054) false).map Grid.toRows)
private def box29713_14_gram32_left : Option (Grid 12) := box29713_14_gram32_leftRows.map Grid.ofRows
private theorem box29713_14_gram32_left_eq : splitChild? row29713Orientation.signs box29713_14_gram32_run0 0 0 1 10 (105467552295054) false = box29713_14_gram32_left := by decide +kernel

private def box29713_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram32_run0 0 0 1 10 (105467552295054) true).map Grid.toRows)
private def box29713_14_gram32_right : Option (Grid 12) := box29713_14_gram32_rightRows.map Grid.ofRows
private theorem box29713_14_gram32_right_eq : splitChild? row29713Orientation.signs box29713_14_gram32_run0 0 0 1 10 (105467552295054) true = box29713_14_gram32_right := by decide +kernel

private def box29713_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram32_left.bind (run row29713Orientation.signs 32 0xa83183b9b8a6b6a5b3a581a4a874a843867287a153a143a1a541a47083b9b8a676a5a874a86464538672706287a143a140a176a071a0a470754063ba60bab3a5b0a5b36571a4a874a86453a1b0a150a140a1a451a031))).map Grid.toRows)
private def box29713_14_gram33_run0 : Option (Grid 12) := box29713_14_gram33_run0Rows.map Grid.ofRows
private theorem box29713_14_gram33_run0_eq : (box29713_14_gram32_left.bind (run row29713Orientation.signs 32 0xa83183b9b8a6b6a5b3a581a4a874a843867287a153a143a1a541a47083b9b8a676a5a874a86464538672706287a143a140a176a071a0a470754063ba60bab3a5b0a5b36571a4a874a86453a1b0a150a140a1a451a031)) = box29713_14_gram33_run0 := by decide +kernel

private def box29713_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram33_run0.bind (run row29713Orientation.signs 11 0xa83183b9b8a6b6a5b3a581a4a874a843867287a153a1))).map Grid.toRows)
private def box29713_14_gram33_run32 : Option (Grid 12) := box29713_14_gram33_run32Rows.map Grid.ofRows
private theorem box29713_14_gram33_run32_eq : (box29713_14_gram33_run0.bind (run row29713Orientation.signs 11 0xa83183b9b8a6b6a5b3a581a4a874a843867287a153a1)) = box29713_14_gram33_run32 := by decide +kernel

private theorem box29713_14_gram33_run : box29713_14_gram32_left.bind (run row29713Orientation.signs 43 0xa83183b9b8a6b6a5b3a581a4a874a843867287a153a143a1a541a47083b9b8a676a5a874a86464538672706287a143a140a176a071a0a470754063ba60bab3a5b0a5b36571a4a874a86453a1b0a150a140a1a451a031) = box29713_14_gram33_run32 :=
  run_from_eq row29713Orientation.signs 32 11 0xa83183b9b8a6b6a5b3a581a4a874a843867287a153a143a1a541a47083b9b8a676a5a874a86464538672706287a143a140a176a071a0a470754063ba60bab3a5b0a5b36571a4a874a86453a1b0a150a140a1a451a031 box29713_14_gram33_run0_eq (box29713_14_gram33_run32_eq)

def box29713_14_gram33 : Tree 12 := .close 43 0xa83183b9b8a6b6a5b3a581a4a874a843867287a153a143a1a541a47083b9b8a676a5a874a86464538672706287a143a140a176a071a0a470754063ba60bab3a5b0a5b36571a4a874a86453a1b0a150a140a1a451a031
private theorem box29713_14_gram33_checked : box29713_14_gram33.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box29713_14_gram33_run (by decide +kernel)

private def box29713_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram32_right.bind (run row29713Orientation.signs 16 0xa87487a176a071a0a47060bab365b065a874604343a1b0a150a140a1a451a031))).map Grid.toRows)
private def box29713_14_gram34_run0 : Option (Grid 12) := box29713_14_gram34_run0Rows.map Grid.ofRows
private theorem box29713_14_gram34_run0_eq : (box29713_14_gram32_right.bind (run row29713Orientation.signs 16 0xa87487a176a071a0a47060bab365b065a874604343a1b0a150a140a1a451a031)) = box29713_14_gram34_run0 := by decide +kernel

private theorem box29713_14_gram34_run : box29713_14_gram32_right.bind (run row29713Orientation.signs 16 0xa87487a176a071a0a47060bab365b065a874604343a1b0a150a140a1a451a031) = box29713_14_gram34_run0 :=
  box29713_14_gram34_run0_eq

private def box29713_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram34_run0 0 0 5 10 (-70349906157693) false).map Grid.toRows)
private def box29713_14_gram34_left : Option (Grid 12) := box29713_14_gram34_leftRows.map Grid.ofRows
private theorem box29713_14_gram34_left_eq : splitChild? row29713Orientation.signs box29713_14_gram34_run0 0 0 5 10 (-70349906157693) false = box29713_14_gram34_left := by decide +kernel

private def box29713_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram34_run0 0 0 5 10 (-70349906157693) true).map Grid.toRows)
private def box29713_14_gram34_right : Option (Grid 12) := box29713_14_gram34_rightRows.map Grid.ofRows
private theorem box29713_14_gram34_right_eq : splitChild? row29713Orientation.signs box29713_14_gram34_run0 0 0 5 10 (-70349906157693) true = box29713_14_gram34_right := by decide +kernel

private def box29713_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram34_left.bind (run row29713Orientation.signs 32 0x61546483618363ba83b9b398b8a68174a8648364867287a1b891a83183b9b8a664b576a5b4a5a8748174a85387538543867287a173a143a17541b4a071a0a47083b9a864b1a385637062b861b1a063ba60bab6a576a5b3a561a5b0a553a150a1))).map Grid.toRows)
private def box29713_14_gram35_run0 : Option (Grid 12) := box29713_14_gram35_run0Rows.map Grid.ofRows
private theorem box29713_14_gram35_run0_eq : (box29713_14_gram34_left.bind (run row29713Orientation.signs 32 0x61546483618363ba83b9b398b8a68174a8648364867287a1b891a83183b9b8a664b576a5b4a5a8748174a85387538543867287a173a143a17541b4a071a0a47083b9a864b1a385637062b861b1a063ba60bab6a576a5b3a561a5b0a553a150a1)) = box29713_14_gram35_run0 := by decide +kernel

private def box29713_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram35_run0.bind (run row29713Orientation.signs 16 0x61546483618363ba83b9b398b8a68174a8648364867287a1b891a83183b9b8a6))).map Grid.toRows)
private def box29713_14_gram35_run32 : Option (Grid 12) := box29713_14_gram35_run32Rows.map Grid.ofRows
private theorem box29713_14_gram35_run32_eq : (box29713_14_gram35_run0.bind (run row29713Orientation.signs 16 0x61546483618363ba83b9b398b8a68174a8648364867287a1b891a83183b9b8a6)) = box29713_14_gram35_run32 := by decide +kernel

private theorem box29713_14_gram35_run : box29713_14_gram34_left.bind (run row29713Orientation.signs 48 0x61546483618363ba83b9b398b8a68174a8648364867287a1b891a83183b9b8a664b576a5b4a5a8748174a85387538543867287a173a143a17541b4a071a0a47083b9a864b1a385637062b861b1a063ba60bab6a576a5b3a561a5b0a553a150a1) = box29713_14_gram35_run32 :=
  run_from_eq row29713Orientation.signs 32 16 0x61546483618363ba83b9b398b8a68174a8648364867287a1b891a83183b9b8a664b576a5b4a5a8748174a85387538543867287a173a143a17541b4a071a0a47083b9a864b1a385637062b861b1a063ba60bab6a576a5b3a561a5b0a553a150a1 box29713_14_gram35_run0_eq (box29713_14_gram35_run32_eq)

def box29713_14_gram35 : Tree 12 := .close 48 0x61546483618363ba83b9b398b8a68174a8648364867287a1b891a83183b9b8a664b576a5b4a5a8748174a85387538543867287a173a143a17541b4a071a0a47083b9a864b1a385637062b861b1a063ba60bab6a576a5b3a561a5b0a553a150a1
private theorem box29713_14_gram35_checked : box29713_14_gram35.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box29713_14_gram35_run (by decide +kernel)

private def box29713_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram34_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_14_gram36_run0 : Option (Grid 12) := box29713_14_gram36_run0Rows.map Grid.ofRows
private theorem box29713_14_gram36_run0_eq : (box29713_14_gram34_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_14_gram36_run0 := by decide +kernel

private theorem box29713_14_gram36_run : box29713_14_gram34_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_14_gram36_run0 :=
  box29713_14_gram36_run0_eq

def box29713_14_gram36 : Tree 12 := .close 1 0xb6a5
private theorem box29713_14_gram36_checked : box29713_14_gram36.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box29713_14_gram36_run (by decide +kernel)

def box29713_14_gram34 : Tree 12 := .split 16 0xa87487a176a071a0a47060bab365b065a874604343a1b0a150a140a1a451a031 5 10 (-70349906157693) box29713_14_gram35 box29713_14_gram36
private theorem box29713_14_gram34_checked : box29713_14_gram34.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box29713_14_gram34_run box29713_14_gram34_left_eq box29713_14_gram34_right_eq box29713_14_gram35_checked box29713_14_gram36_checked

def box29713_14_gram32 : Tree 12 := .split 2 0xb6a576a5 1 10 (105467552295054) box29713_14_gram33 box29713_14_gram34
private theorem box29713_14_gram32_checked : box29713_14_gram32.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box29713_14_gram32_run box29713_14_gram32_left_eq box29713_14_gram32_right_eq box29713_14_gram33_checked box29713_14_gram34_checked

def box29713_14_gram24 : Tree 12 := .split 2 0x872171a0 5 10 (-78664214937489) box29713_14_gram25 box29713_14_gram32
private theorem box29713_14_gram24_checked : box29713_14_gram24.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box29713_14_gram24_run box29713_14_gram24_left_eq box29713_14_gram24_right_eq box29713_14_gram25_checked box29713_14_gram32_checked

def box29713_14_gram16 : Tree 12 := .split 0 0x0 1 10 (95074690371571) box29713_14_gram17 box29713_14_gram24
private theorem box29713_14_gram16_checked : box29713_14_gram16.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box29713_14_gram16_run box29713_14_gram16_left_eq box29713_14_gram16_right_eq box29713_14_gram17_checked box29713_14_gram24_checked

private def box29713_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram15_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_14_gram37_run0 : Option (Grid 12) := box29713_14_gram37_run0Rows.map Grid.ofRows
private theorem box29713_14_gram37_run0_eq : (box29713_14_gram15_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_14_gram37_run0 := by decide +kernel

private theorem box29713_14_gram37_run : box29713_14_gram15_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_14_gram37_run0 :=
  box29713_14_gram37_run0_eq

def box29713_14_gram37 : Tree 12 := .close 1 0xb6a5
private theorem box29713_14_gram37_checked : box29713_14_gram37.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box29713_14_gram37_run (by decide +kernel)

def box29713_14_gram15 : Tree 12 := .split 0 0x0 5 10 (-62035597377896) box29713_14_gram16 box29713_14_gram37
theorem box29713_14_gram15_checked : box29713_14_gram15.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box29713_14_gram15_run box29713_14_gram15_left_eq box29713_14_gram15_right_eq box29713_14_gram16_checked box29713_14_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

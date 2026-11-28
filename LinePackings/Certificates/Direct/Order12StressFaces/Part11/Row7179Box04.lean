module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7179 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7179_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7179Pattern row7179Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box7179_4_start : Option (Grid 12) := box7179_4_startRows.map Grid.ofRows
private theorem box7179_4_start_eq : (some (angleStart row7179Pattern row7179Cuts (205265626766245, 205635062673177))) = box7179_4_start := by decide +kernel

private def box7179_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_4_start.bind (run row7179Orientation.signs 22 0xb06253613210b286b26551a4a183a08351638270217065b853a8a875b865a673a07370636572403176212170))).map Grid.toRows)
private def box7179_4_gram0_run0 : Option (Grid 12) := box7179_4_gram0_run0Rows.map Grid.ofRows
private theorem box7179_4_gram0_run0_eq : (box7179_4_start.bind (run row7179Orientation.signs 22 0xb06253613210b286b26551a4a183a08351638270217065b853a8a875b865a673a07370636572403176212170)) = box7179_4_gram0_run0 := by decide +kernel

private theorem box7179_4_gram0_run : box7179_4_start.bind (run row7179Orientation.signs 22 0xb06253613210b286b26551a4a183a08351638270217065b853a8a875b865a673a07370636572403176212170) = box7179_4_gram0_run0 :=
  box7179_4_gram0_run0_eq

private def box7179_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_4_gram0_run0 0 0 3 5 (-108516243907956) false).map Grid.toRows)
private def box7179_4_gram0_left : Option (Grid 12) := box7179_4_gram0_leftRows.map Grid.ofRows
private theorem box7179_4_gram0_left_eq : splitChild? row7179Orientation.signs box7179_4_gram0_run0 0 0 3 5 (-108516243907956) false = box7179_4_gram0_left := by decide +kernel

private def box7179_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_4_gram0_run0 0 0 3 5 (-108516243907956) true).map Grid.toRows)
private def box7179_4_gram0_right : Option (Grid 12) := box7179_4_gram0_rightRows.map Grid.ofRows
private theorem box7179_4_gram0_right_eq : splitChild? row7179Orientation.signs box7179_4_gram0_run0 0 0 3 5 (-108516243907956) true = box7179_4_gram0_right := by decide +kernel

private def box7179_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_4_gram0_left.bind (run row7179Orientation.signs 30 0x60526581603161a851865086a685a8758175a1547183518360838673875354a1536176516531a680a086a685a875a175a15471835183867351638753))).map Grid.toRows)
private def box7179_4_gram1_run0 : Option (Grid 12) := box7179_4_gram1_run0Rows.map Grid.ofRows
private theorem box7179_4_gram1_run0_eq : (box7179_4_gram0_left.bind (run row7179Orientation.signs 30 0x60526581603161a851865086a685a8758175a1547183518360838673875354a1536176516531a680a086a685a875a175a15471835183867351638753)) = box7179_4_gram1_run0 := by decide +kernel

private theorem box7179_4_gram1_run : box7179_4_gram0_left.bind (run row7179Orientation.signs 30 0x60526581603161a851865086a685a8758175a1547183518360838673875354a1536176516531a680a086a685a875a175a15471835183867351638753) = box7179_4_gram1_run0 :=
  box7179_4_gram1_run0_eq

def box7179_4_gram1 : Tree 12 := .close 30 0x60526581603161a851865086a685a8758175a1547183518360838673875354a1536176516531a680a086a685a875a175a15471835183867351638753
private theorem box7179_4_gram1_checked : box7179_4_gram1.checkToFrom row7179Orientation.signs (fun _ => false) box7179_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box7179_4_gram1_run (by decide +kernel)

private def box7179_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_4_gram0_right.bind (run row7179Orientation.signs 27 0xa6b7ba53b380b086b86551a4a183b083a083608386a36521a68053a8a6b7a086a8755163ba53875353a8a6b7b385a875b375ba538753))).map Grid.toRows)
private def box7179_4_gram2_run0 : Option (Grid 12) := box7179_4_gram2_run0Rows.map Grid.ofRows
private theorem box7179_4_gram2_run0_eq : (box7179_4_gram0_right.bind (run row7179Orientation.signs 27 0xa6b7ba53b380b086b86551a4a183b083a083608386a36521a68053a8a6b7a086a8755163ba53875353a8a6b7b385a875b375ba538753)) = box7179_4_gram2_run0 := by decide +kernel

private theorem box7179_4_gram2_run : box7179_4_gram0_right.bind (run row7179Orientation.signs 27 0xa6b7ba53b380b086b86551a4a183b083a083608386a36521a68053a8a6b7a086a8755163ba53875353a8a6b7b385a875b375ba538753) = box7179_4_gram2_run0 :=
  box7179_4_gram2_run0_eq

private def box7179_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_4_gram2_run0 0 0 2 3 (79424836942814) false).map Grid.toRows)
private def box7179_4_gram2_left : Option (Grid 12) := box7179_4_gram2_leftRows.map Grid.ofRows
private theorem box7179_4_gram2_left_eq : splitChild? row7179Orientation.signs box7179_4_gram2_run0 0 0 2 3 (79424836942814) false = box7179_4_gram2_left := by decide +kernel

private def box7179_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_4_gram2_run0 0 0 2 3 (79424836942814) true).map Grid.toRows)
private def box7179_4_gram2_right : Option (Grid 12) := box7179_4_gram2_rightRows.map Grid.ofRows
private theorem box7179_4_gram2_right_eq : splitChild? row7179Orientation.signs box7179_4_gram2_run0 0 0 2 3 (79424836942814) true = box7179_4_gram2_right := by decide +kernel

private def box7179_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_4_gram2_left.bind (run row7179Orientation.signs 32 0x86a3a6802130a6b7518686a38163ba533261762165216130213095b8a6b75186b865b36586a3ba536032326176216521a680613021305186b36586a3603232616521a68061302130a6b7513260323261762161308163216360323261))).map Grid.toRows)
private def box7179_4_gram3_run0 : Option (Grid 12) := box7179_4_gram3_run0Rows.map Grid.ofRows
private theorem box7179_4_gram3_run0_eq : (box7179_4_gram2_left.bind (run row7179Orientation.signs 32 0x86a3a6802130a6b7518686a38163ba533261762165216130213095b8a6b75186b865b36586a3ba536032326176216521a680613021305186b36586a3603232616521a68061302130a6b7513260323261762161308163216360323261)) = box7179_4_gram3_run0 := by decide +kernel

private def box7179_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_4_gram3_run0.bind (run row7179Orientation.signs 14 0x86a3a6802130a6b7518686a38163ba533261762165216130213095b8))).map Grid.toRows)
private def box7179_4_gram3_run32 : Option (Grid 12) := box7179_4_gram3_run32Rows.map Grid.ofRows
private theorem box7179_4_gram3_run32_eq : (box7179_4_gram3_run0.bind (run row7179Orientation.signs 14 0x86a3a6802130a6b7518686a38163ba533261762165216130213095b8)) = box7179_4_gram3_run32 := by decide +kernel

private theorem box7179_4_gram3_run : box7179_4_gram2_left.bind (run row7179Orientation.signs 46 0x86a3a6802130a6b7518686a38163ba533261762165216130213095b8a6b75186b865b36586a3ba536032326176216521a680613021305186b36586a3603232616521a68061302130a6b7513260323261762161308163216360323261) = box7179_4_gram3_run32 :=
  run_from_eq row7179Orientation.signs 32 14 0x86a3a6802130a6b7518686a38163ba533261762165216130213095b8a6b75186b865b36586a3ba536032326176216521a680613021305186b36586a3603232616521a68061302130a6b7513260323261762161308163216360323261 box7179_4_gram3_run0_eq (box7179_4_gram3_run32_eq)

private def box7179_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_4_gram3_run32 0 0 3 5 (-78574535522282) false).map Grid.toRows)
private def box7179_4_gram3_left : Option (Grid 12) := box7179_4_gram3_leftRows.map Grid.ofRows
private theorem box7179_4_gram3_left_eq : splitChild? row7179Orientation.signs box7179_4_gram3_run32 0 0 3 5 (-78574535522282) false = box7179_4_gram3_left := by decide +kernel

private def box7179_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_4_gram3_run32 0 0 3 5 (-78574535522282) true).map Grid.toRows)
private def box7179_4_gram3_right : Option (Grid 12) := box7179_4_gram3_rightRows.map Grid.ofRows
private theorem box7179_4_gram3_right_eq : splitChild? row7179Orientation.signs box7179_4_gram3_run32 0 0 3 5 (-78574535522282) true = box7179_4_gram3_right := by decide +kernel

private def box7179_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_4_gram3_left.bind (run row7179Orientation.signs 32 0x54a354a154614321421064b9b4a996b842a5a285b865826586a3ba5340a143919651a941652195b8a6b79586b865b365916591a451a4a154a183a08354a196517621652196b8a186a875b375a375b865a154718351835163ba5387536521))).map Grid.toRows)
private def box7179_4_gram4_run0 : Option (Grid 12) := box7179_4_gram4_run0Rows.map Grid.ofRows
private theorem box7179_4_gram4_run0_eq : (box7179_4_gram3_left.bind (run row7179Orientation.signs 32 0x54a354a154614321421064b9b4a996b842a5a285b865826586a3ba5340a143919651a941652195b8a6b79586b865b365916591a451a4a154a183a08354a196517621652196b8a186a875b375a375b865a154718351835163ba5387536521)) = box7179_4_gram4_run0 := by decide +kernel

private def box7179_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_4_gram4_run0.bind (run row7179Orientation.signs 15 0x54a354a154614321421064b9b4a996b842a5a285b865826586a3ba5340a1))).map Grid.toRows)
private def box7179_4_gram4_run32 : Option (Grid 12) := box7179_4_gram4_run32Rows.map Grid.ofRows
private theorem box7179_4_gram4_run32_eq : (box7179_4_gram4_run0.bind (run row7179Orientation.signs 15 0x54a354a154614321421064b9b4a996b842a5a285b865826586a3ba5340a1)) = box7179_4_gram4_run32 := by decide +kernel

private theorem box7179_4_gram4_run : box7179_4_gram3_left.bind (run row7179Orientation.signs 47 0x54a354a154614321421064b9b4a996b842a5a285b865826586a3ba5340a143919651a941652195b8a6b79586b865b365916591a451a4a154a183a08354a196517621652196b8a186a875b375a375b865a154718351835163ba5387536521) = box7179_4_gram4_run32 :=
  run_from_eq row7179Orientation.signs 32 15 0x54a354a154614321421064b9b4a996b842a5a285b865826586a3ba5340a143919651a941652195b8a6b79586b865b365916591a451a4a154a183a08354a196517621652196b8a186a875b375a375b865a154718351835163ba5387536521 box7179_4_gram4_run0_eq (box7179_4_gram4_run32_eq)

def box7179_4_gram4 : Tree 12 := .close 47 0x54a354a154614321421064b9b4a996b842a5a285b865826586a3ba5340a143919651a941652195b8a6b79586b865b365916591a451a4a154a183a08354a196517621652196b8a186a875b375a375b865a154718351835163ba5387536521
private theorem box7179_4_gram4_checked : box7179_4_gram4.checkToFrom row7179Orientation.signs (fun _ => false) box7179_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box7179_4_gram4_run (by decide +kernel)

private def box7179_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_4_gram3_right.bind (run row7179Orientation.signs 2 0x85b78753))).map Grid.toRows)
private def box7179_4_gram5_run0 : Option (Grid 12) := box7179_4_gram5_run0Rows.map Grid.ofRows
private theorem box7179_4_gram5_run0_eq : (box7179_4_gram3_right.bind (run row7179Orientation.signs 2 0x85b78753)) = box7179_4_gram5_run0 := by decide +kernel

private theorem box7179_4_gram5_run : box7179_4_gram3_right.bind (run row7179Orientation.signs 2 0x85b78753) = box7179_4_gram5_run0 :=
  box7179_4_gram5_run0_eq

def box7179_4_gram5 : Tree 12 := .close 2 0x85b78753
private theorem box7179_4_gram5_checked : box7179_4_gram5.checkToFrom row7179Orientation.signs (fun _ => false) box7179_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box7179_4_gram5_run (by decide +kernel)

def box7179_4_gram3 : Tree 12 := .split 46 0x86a3a6802130a6b7518686a38163ba533261762165216130213095b8a6b75186b865b36586a3ba536032326176216521a680613021305186b36586a3603232616521a68061302130a6b7513260323261762161308163216360323261 3 5 (-78574535522282) box7179_4_gram4 box7179_4_gram5
private theorem box7179_4_gram3_checked : box7179_4_gram3.checkToFrom row7179Orientation.signs (fun _ => false) box7179_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box7179_4_gram3_run box7179_4_gram3_left_eq box7179_4_gram3_right_eq box7179_4_gram4_checked box7179_4_gram5_checked

private def box7179_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_4_gram2_right.bind (run row7179Orientation.signs 32 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285a875a375b865b3658265b165b1a4a15486a38173ba53a653506271325132603243717251403165217421b4508730213042103210a6b753b751b754a7a1865186b086508642a5a285a875b375b865b3658265b16586a381737063a6535062713260324371725140317621652174218730213042103210a6b753b7518642a5a285b365826586a381737063ba53a653b1527132513260324371762165217421213042103210a6b7518642a5a285b365826586a381737132513276216521a6802130))).map Grid.toRows)
private def box7179_4_gram6_run0 : Option (Grid 12) := box7179_4_gram6_run0Rows.map Grid.ofRows
private theorem box7179_4_gram6_run0_eq : (box7179_4_gram2_right.bind (run row7179Orientation.signs 32 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285a875a375b865b3658265b165b1a4a15486a38173ba53a653506271325132603243717251403165217421b4508730213042103210a6b753b751b754a7a1865186b086508642a5a285a875b375b865b3658265b16586a381737063a6535062713260324371725140317621652174218730213042103210a6b753b7518642a5a285b365826586a381737063ba53a653b1527132513260324371762165217421213042103210a6b7518642a5a285b365826586a381737132513276216521a6802130)) = box7179_4_gram6_run0 := by decide +kernel

private def box7179_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_4_gram6_run0.bind (run row7179Orientation.signs 32 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285a875a375b865b3658265b165b1a4a15486a38173ba53a653506271325132603243717251403165217421b4508730213042103210a6b753b751b754a7a1865186b086508642a5a285a875b375b865b3658265b16586a381737063a6535062713260324371725140317621652174218730213042103210a6b753b7518642a5a285))).map Grid.toRows)
private def box7179_4_gram6_run32 : Option (Grid 12) := box7179_4_gram6_run32Rows.map Grid.ofRows
private theorem box7179_4_gram6_run32_eq : (box7179_4_gram6_run0.bind (run row7179Orientation.signs 32 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285a875a375b865b3658265b165b1a4a15486a38173ba53a653506271325132603243717251403165217421b4508730213042103210a6b753b751b754a7a1865186b086508642a5a285a875b375b865b3658265b16586a381737063a6535062713260324371725140317621652174218730213042103210a6b753b7518642a5a285)) = box7179_4_gram6_run32 := by decide +kernel

private def box7179_4_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_4_gram6_run32.bind (run row7179Orientation.signs 32 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285a875a375b865b3658265b165b1a4a15486a38173ba53a653506271325132603243717251403165217421b4508730213042103210a6b753b751b754a7a1865186))).map Grid.toRows)
private def box7179_4_gram6_run64 : Option (Grid 12) := box7179_4_gram6_run64Rows.map Grid.ofRows
private theorem box7179_4_gram6_run64_eq : (box7179_4_gram6_run32.bind (run row7179Orientation.signs 32 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285a875a375b865b3658265b165b1a4a15486a38173ba53a653506271325132603243717251403165217421b4508730213042103210a6b753b751b754a7a1865186)) = box7179_4_gram6_run64 := by decide +kernel

private def box7179_4_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_4_gram6_run64.bind (run row7179Orientation.signs 32 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285))).map Grid.toRows)
private def box7179_4_gram6_run96 : Option (Grid 12) := box7179_4_gram6_run96Rows.map Grid.ofRows
private theorem box7179_4_gram6_run96_eq : (box7179_4_gram6_run64.bind (run row7179Orientation.signs 32 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285)) = box7179_4_gram6_run96 := by decide +kernel

private def box7179_4_gram6_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_4_gram6_run96.bind (run row7179Orientation.signs 3 0xb241b4214230))).map Grid.toRows)
private def box7179_4_gram6_run128 : Option (Grid 12) := box7179_4_gram6_run128Rows.map Grid.ofRows
private theorem box7179_4_gram6_run128_eq : (box7179_4_gram6_run96.bind (run row7179Orientation.signs 3 0xb241b4214230)) = box7179_4_gram6_run128 := by decide +kernel

private theorem box7179_4_gram6_run : box7179_4_gram2_right.bind (run row7179Orientation.signs 131 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285a875a375b865b3658265b165b1a4a15486a38173ba53a653506271325132603243717251403165217421b4508730213042103210a6b753b751b754a7a1865186b086508642a5a285a875b375b865b3658265b16586a381737063a6535062713260324371725140317621652174218730213042103210a6b753b7518642a5a285b365826586a381737063ba53a653b1527132513260324371762165217421213042103210a6b7518642a5a285b365826586a381737132513276216521a6802130) = box7179_4_gram6_run128 :=
  run_from_eq row7179Orientation.signs 32 99 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285a875a375b865b3658265b165b1a4a15486a38173ba53a653506271325132603243717251403165217421b4508730213042103210a6b753b751b754a7a1865186b086508642a5a285a875b375b865b3658265b16586a381737063a6535062713260324371725140317621652174218730213042103210a6b753b7518642a5a285b365826586a381737063ba53a653b1527132513260324371762165217421213042103210a6b7518642a5a285b365826586a381737132513276216521a6802130 box7179_4_gram6_run0_eq (run_from_eq row7179Orientation.signs 32 67 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285a875a375b865b3658265b165b1a4a15486a38173ba53a653506271325132603243717251403165217421b4508730213042103210a6b753b751b754a7a1865186b086508642a5a285a875b375b865b3658265b16586a381737063a6535062713260324371725140317621652174218730213042103210a6b753b7518642a5a285 box7179_4_gram6_run32_eq (run_from_eq row7179Orientation.signs 32 35 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285a875a375b865b3658265b165b1a4a15486a38173ba53a653506271325132603243717251403165217421b4508730213042103210a6b753b751b754a7a1865186 box7179_4_gram6_run64_eq (run_from_eq row7179Orientation.signs 32 3 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285 box7179_4_gram6_run96_eq (box7179_4_gram6_run128_eq))))

def box7179_4_gram6 : Tree 12 := .close 131 0xb241b421423040b542a5a2858265b165b1a451a4a15454a3b263ba53b453b37254b1b571b251403165214321b45021304210321053b751b754a7a1865186b086508642a5a285a875a375b865b3658265b165b1a4a15486a38173ba53a653506271325132603243717251403165217421b4508730213042103210a6b753b751b754a7a1865186b086508642a5a285a875b375b865b3658265b16586a381737063a6535062713260324371725140317621652174218730213042103210a6b753b7518642a5a285b365826586a381737063ba53a653b1527132513260324371762165217421213042103210a6b7518642a5a285b365826586a381737132513276216521a6802130
private theorem box7179_4_gram6_checked : box7179_4_gram6.checkToFrom row7179Orientation.signs (fun _ => false) box7179_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box7179_4_gram6_run (by decide +kernel)

def box7179_4_gram2 : Tree 12 := .split 27 0xa6b7ba53b380b086b86551a4a183b083a083608386a36521a68053a8a6b7a086a8755163ba53875353a8a6b7b385a875b375ba538753 2 3 (79424836942814) box7179_4_gram3 box7179_4_gram6
private theorem box7179_4_gram2_checked : box7179_4_gram2.checkToFrom row7179Orientation.signs (fun _ => false) box7179_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box7179_4_gram2_run box7179_4_gram2_left_eq box7179_4_gram2_right_eq box7179_4_gram3_checked box7179_4_gram6_checked

def box7179_4_gram0 : Tree 12 := .split 22 0xb06253613210b286b26551a4a183a08351638270217065b853a8a875b865a673a07370636572403176212170 3 5 (-108516243907956) box7179_4_gram1 box7179_4_gram2
private theorem box7179_4_gram0_checked : box7179_4_gram0.checkToFrom row7179Orientation.signs (fun _ => false) box7179_4_start = true :=
  Tree.checkToFrom_split_eq box7179_4_gram0_run box7179_4_gram0_left_eq box7179_4_gram0_right_eq box7179_4_gram1_checked box7179_4_gram2_checked

def box7179_4 : CoherenceTree 12 := .box box7179_4_gram0

theorem box7179_4_checked : box7179_4.withAngles row7179Pattern row7179Orientation.signs row7179Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7179Pattern) (s := row7179Orientation.signs) (cuts := row7179Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box7179_4_gram0)
    box7179_4_start_eq box7179_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row1373Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 1373 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box1373_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row1373Pattern row1373Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box1373_4_start : Option (Grid 12) := box1373_4_startRows.map Grid.ofRows
private theorem box1373_4_start_eq : (some (angleStart row1373Pattern row1373Cuts (205265626766245, 205635062673177))) = box1373_4_start := by decide +kernel

private def box1373_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_start.bind (run row1373Orientation.signs 8 0x91439381a8658431403165a89586a285a865826591843184843165a8a865318465a8a185a8659143658284313180))).map Grid.toRows)
private def box1373_4_gram0_run0 : Option (Grid 12) := box1373_4_gram0_run0Rows.map Grid.ofRows
private theorem box1373_4_gram0_run0_eq : (box1373_4_start.bind (run row1373Orientation.signs 8 0x91439381a8658431403165a89586a285a865826591843184843165a8a865318465a8a185a8659143658284313180)) = box1373_4_gram0_run0 := by decide +kernel

private def box1373_4_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram0_run0.bind (run row1373Orientation.signs 8 0x91439381a8658431403165a89586a285a865826591843184843165a8a865))).map Grid.toRows)
private def box1373_4_gram0_run8 : Option (Grid 12) := box1373_4_gram0_run8Rows.map Grid.ofRows
private theorem box1373_4_gram0_run8_eq : (box1373_4_gram0_run0.bind (run row1373Orientation.signs 8 0x91439381a8658431403165a89586a285a865826591843184843165a8a865)) = box1373_4_gram0_run8 := by decide +kernel

private def box1373_4_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram0_run8.bind (run row1373Orientation.signs 7 0x91439381a8658431403165a89586))).map Grid.toRows)
private def box1373_4_gram0_run16 : Option (Grid 12) := box1373_4_gram0_run16Rows.map Grid.ofRows
private theorem box1373_4_gram0_run16_eq : (box1373_4_gram0_run8.bind (run row1373Orientation.signs 7 0x91439381a8658431403165a89586)) = box1373_4_gram0_run16 := by decide +kernel

private theorem box1373_4_gram0_run : box1373_4_start.bind (run row1373Orientation.signs 23 0x91439381a8658431403165a89586a285a865826591843184843165a8a865318465a8a185a8659143658284313180) = box1373_4_gram0_run16 :=
  run_from_eq row1373Orientation.signs 8 15 0x91439381a8658431403165a89586a285a865826591843184843165a8a865318465a8a185a8659143658284313180 box1373_4_gram0_run0_eq (run_from_eq row1373Orientation.signs 8 7 0x91439381a8658431403165a89586a285a865826591843184843165a8a865 box1373_4_gram0_run8_eq (box1373_4_gram0_run16_eq))

private def box1373_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram0_run16 0 0 0 5 (111770001300543) false).map Grid.toRows)
private def box1373_4_gram0_left : Option (Grid 12) := box1373_4_gram0_leftRows.map Grid.ofRows
private theorem box1373_4_gram0_left_eq : splitChild? row1373Orientation.signs box1373_4_gram0_run16 0 0 0 5 (111770001300543) false = box1373_4_gram0_left := by decide +kernel

private def box1373_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram0_run16 0 0 0 5 (111770001300543) true).map Grid.toRows)
private def box1373_4_gram0_right : Option (Grid 12) := box1373_4_gram0_rightRows.map Grid.ofRows
private theorem box1373_4_gram0_right_eq : splitChild? row1373Orientation.signs box1373_4_gram0_run16 0 0 0 5 (111770001300543) true = box1373_4_gram0_right := by decide +kernel

private theorem box1373_4_gram1_run : box1373_4_gram0_left.bind (run row1373Orientation.signs 0 0x0) = box1373_4_gram0_left :=
  run_from_zero row1373Orientation.signs 0 box1373_4_gram0_left

private def box1373_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram0_left 0 0 3 5 (-116023087929988) false).map Grid.toRows)
private def box1373_4_gram1_left : Option (Grid 12) := box1373_4_gram1_leftRows.map Grid.ofRows
private theorem box1373_4_gram1_left_eq : splitChild? row1373Orientation.signs box1373_4_gram0_left 0 0 3 5 (-116023087929988) false = box1373_4_gram1_left := by decide +kernel

private def box1373_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram0_left 0 0 3 5 (-116023087929988) true).map Grid.toRows)
private def box1373_4_gram1_right : Option (Grid 12) := box1373_4_gram1_rightRows.map Grid.ofRows
private theorem box1373_4_gram1_right_eq : splitChild? row1373Orientation.signs box1373_4_gram0_left 0 0 3 5 (-116023087929988) true = box1373_4_gram1_right := by decide +kernel

private def box1373_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram1_left.bind (run row1373Orientation.signs 5 0x6430a365615360535431))).map Grid.toRows)
private def box1373_4_gram2_run0 : Option (Grid 12) := box1373_4_gram2_run0Rows.map Grid.ofRows
private theorem box1373_4_gram2_run0_eq : (box1373_4_gram1_left.bind (run row1373Orientation.signs 5 0x6430a365615360535431)) = box1373_4_gram2_run0 := by decide +kernel

private theorem box1373_4_gram2_run : box1373_4_gram1_left.bind (run row1373Orientation.signs 5 0x6430a365615360535431) = box1373_4_gram2_run0 :=
  box1373_4_gram2_run0_eq

private def box1373_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram2_run0 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box1373_4_gram2_left : Option (Grid 12) := box1373_4_gram2_leftRows.map Grid.ofRows
private theorem box1373_4_gram2_left_eq : splitChild? row1373Orientation.signs box1373_4_gram2_run0 0 0 0 5 (64837470614226) false = box1373_4_gram2_left := by decide +kernel

private def box1373_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram2_run0 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box1373_4_gram2_right : Option (Grid 12) := box1373_4_gram2_rightRows.map Grid.ofRows
private theorem box1373_4_gram2_right_eq : splitChild? row1373Orientation.signs box1373_4_gram2_run0 0 0 0 5 (64837470614226) true = box1373_4_gram2_right := by decide +kernel

private def box1373_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram2_left.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a1636053a38153616531a450715061205486a186a1953175a075a865a065a06360536451653150217150315021507120612095a8605350212150))).map Grid.toRows)
private def box1373_4_gram3_run0 : Option (Grid 12) := box1373_4_gram3_run0Rows.map Grid.ofRows
private theorem box1373_4_gram3_run0_eq : (box1373_4_gram2_left.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a1636053a38153616531a450715061205486a186a1953175a075a865a065a06360536451653150217150315021507120612095a8605350212150)) = box1373_4_gram3_run0 := by decide +kernel

private def box1373_4_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram3_run0.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a1636053a38153616531a450715061205486a186a1953175a075a865a065a06360536451653150217150))).map Grid.toRows)
private def box1373_4_gram3_run8 : Option (Grid 12) := box1373_4_gram3_run8Rows.map Grid.ofRows
private theorem box1373_4_gram3_run8_eq : (box1373_4_gram3_run0.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a1636053a38153616531a450715061205486a186a1953175a075a865a065a06360536451653150217150)) = box1373_4_gram3_run8 := by decide +kernel

private def box1373_4_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram3_run8.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a1636053a38153616531a450715061205486a186a1953175a075))).map Grid.toRows)
private def box1373_4_gram3_run16 : Option (Grid 12) := box1373_4_gram3_run16Rows.map Grid.ofRows
private theorem box1373_4_gram3_run16_eq : (box1373_4_gram3_run8.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a1636053a38153616531a450715061205486a186a1953175a075)) = box1373_4_gram3_run16 := by decide +kernel

private def box1373_4_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram3_run16.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a1636053a38153616531))).map Grid.toRows)
private def box1373_4_gram3_run24 : Option (Grid 12) := box1373_4_gram3_run24Rows.map Grid.ofRows
private theorem box1373_4_gram3_run24_eq : (box1373_4_gram3_run16.bind (run row1373Orientation.signs 8 0xa651612061a5a165a174a1636053a38153616531)) = box1373_4_gram3_run24 := by decide +kernel

private def box1373_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram3_run24.bind (run row1373Orientation.signs 2 0xa6516120))).map Grid.toRows)
private def box1373_4_gram3_run32 : Option (Grid 12) := box1373_4_gram3_run32Rows.map Grid.ofRows
private theorem box1373_4_gram3_run32_eq : (box1373_4_gram3_run24.bind (run row1373Orientation.signs 2 0xa6516120)) = box1373_4_gram3_run32 := by decide +kernel

private theorem box1373_4_gram3_run : box1373_4_gram2_left.bind (run row1373Orientation.signs 34 0xa651612061a5a165a174a1636053a38153616531a450715061205486a186a1953175a075a865a065a06360536451653150217150315021507120612095a8605350212150) = box1373_4_gram3_run32 :=
  run_from_eq row1373Orientation.signs 8 26 0xa651612061a5a165a174a1636053a38153616531a450715061205486a186a1953175a075a865a065a06360536451653150217150315021507120612095a8605350212150 box1373_4_gram3_run0_eq (run_from_eq row1373Orientation.signs 8 18 0xa651612061a5a165a174a1636053a38153616531a450715061205486a186a1953175a075a865a065a06360536451653150217150 box1373_4_gram3_run8_eq (run_from_eq row1373Orientation.signs 8 10 0xa651612061a5a165a174a1636053a38153616531a450715061205486a186a1953175a075 box1373_4_gram3_run16_eq (run_from_eq row1373Orientation.signs 8 2 0xa651612061a5a165a174a1636053a38153616531 box1373_4_gram3_run24_eq (box1373_4_gram3_run32_eq))))

def box1373_4_gram3 : Tree 12 := .close 34 0xa651612061a5a165a174a1636053a38153616531a450715061205486a186a1953175a075a865a065a06360536451653150217150315021507120612095a8605350212150
private theorem box1373_4_gram3_checked : box1373_4_gram3.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box1373_4_gram3_run (by decide +kernel)

private def box1373_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram2_right.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a0516531a1653165a1949184653184315431a4505486a186a8653165a0658753536164516531762071206120a06360532150))).map Grid.toRows)
private def box1373_4_gram4_run0 : Option (Grid 12) := box1373_4_gram4_run0Rows.map Grid.ofRows
private theorem box1373_4_gram4_run0_eq : (box1373_4_gram2_right.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a0516531a1653165a1949184653184315431a4505486a186a8653165a0658753536164516531762071206120a06360532150)) = box1373_4_gram4_run0 := by decide +kernel

private def box1373_4_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram4_run0.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a0516531a1653165a1949184653184315431a4505486a186a8653165a06587535361))).map Grid.toRows)
private def box1373_4_gram4_run8 : Option (Grid 12) := box1373_4_gram4_run8Rows.map Grid.ofRows
private theorem box1373_4_gram4_run8_eq : (box1373_4_gram4_run0.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a0516531a1653165a1949184653184315431a4505486a186a8653165a06587535361)) = box1373_4_gram4_run8 := by decide +kernel

private def box1373_4_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram4_run8.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a0516531a1653165a1949184653184315431))).map Grid.toRows)
private def box1373_4_gram4_run16 : Option (Grid 12) := box1373_4_gram4_run16Rows.map Grid.ofRows
private theorem box1373_4_gram4_run16_eq : (box1373_4_gram4_run8.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a0516531a1653165a1949184653184315431)) = box1373_4_gram4_run16 := by decide +kernel

private def box1373_4_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram4_run16.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a051))).map Grid.toRows)
private def box1373_4_gram4_run24 : Option (Grid 12) := box1373_4_gram4_run24Rows.map Grid.ofRows
private theorem box1373_4_gram4_run24_eq : (box1373_4_gram4_run16.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a051)) = box1373_4_gram4_run24 := by decide +kernel

private def box1373_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram4_run24.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a5))).map Grid.toRows)
private def box1373_4_gram4_run32 : Option (Grid 12) := box1373_4_gram4_run32Rows.map Grid.ofRows
private theorem box1373_4_gram4_run32_eq : (box1373_4_gram4_run24.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a5)) = box1373_4_gram4_run32 := by decide +kernel

private def box1373_4_gram4_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram4_run32.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361))).map Grid.toRows)
private def box1373_4_gram4_run40 : Option (Grid 12) := box1373_4_gram4_run40Rows.map Grid.ofRows
private theorem box1373_4_gram4_run40_eq : (box1373_4_gram4_run32.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361)) = box1373_4_gram4_run40 := by decide +kernel

private def box1373_4_gram4_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram4_run40.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a45164515410))).map Grid.toRows)
private def box1373_4_gram4_run48 : Option (Grid 12) := box1373_4_gram4_run48Rows.map Grid.ofRows
private theorem box1373_4_gram4_run48_eq : (box1373_4_gram4_run40.bind (run row1373Orientation.signs 8 0xa651a54154a664a561a5a174715454a1a45164515410)) = box1373_4_gram4_run48 := by decide +kernel

private def box1373_4_gram4_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram4_run48.bind (run row1373Orientation.signs 3 0xa651a54154a6))).map Grid.toRows)
private def box1373_4_gram4_run56 : Option (Grid 12) := box1373_4_gram4_run56Rows.map Grid.ofRows
private theorem box1373_4_gram4_run56_eq : (box1373_4_gram4_run48.bind (run row1373Orientation.signs 3 0xa651a54154a6)) = box1373_4_gram4_run56 := by decide +kernel

private theorem box1373_4_gram4_run : box1373_4_gram2_right.bind (run row1373Orientation.signs 59 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a0516531a1653165a1949184653184315431a4505486a186a8653165a0658753536164516531762071206120a06360532150) = box1373_4_gram4_run56 :=
  run_from_eq row1373Orientation.signs 8 51 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a0516531a1653165a1949184653184315431a4505486a186a8653165a0658753536164516531762071206120a06360532150 box1373_4_gram4_run0_eq (run_from_eq row1373Orientation.signs 8 43 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a0516531a1653165a1949184653184315431a4505486a186a8653165a06587535361 box1373_4_gram4_run8_eq (run_from_eq row1373Orientation.signs 8 35 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a0516531a1653165a1949184653184315431 box1373_4_gram4_run16_eq (run_from_eq row1373Orientation.signs 8 27 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a051 box1373_4_gram4_run24_eq (run_from_eq row1373Orientation.signs 8 19 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a5 box1373_4_gram4_run32_eq (run_from_eq row1373Orientation.signs 8 11 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361 box1373_4_gram4_run40_eq (run_from_eq row1373Orientation.signs 8 3 0xa651a54154a664a561a5a174715454a1a45164515410 box1373_4_gram4_run48_eq (box1373_4_gram4_run56_eq)))))))

def box1373_4_gram4 : Tree 12 := .close 59 0xa651a54154a664a561a5a174715454a1a4516451541064a754a67685a1747183875376435361a451645140516531547064a740a761a57685a1653165a065a1747183a451a0516531a1653165a1949184653184315431a4505486a186a8653165a0658753536164516531762071206120a06360532150
private theorem box1373_4_gram4_checked : box1373_4_gram4.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box1373_4_gram4_run (by decide +kernel)

def box1373_4_gram2 : Tree 12 := .split 5 0x6430a365615360535431 0 5 (64837470614226) box1373_4_gram3 box1373_4_gram4
private theorem box1373_4_gram2_checked : box1373_4_gram2.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box1373_4_gram2_run box1373_4_gram2_left_eq box1373_4_gram2_right_eq box1373_4_gram3_checked box1373_4_gram4_checked

private def box1373_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram1_right.bind (run row1373Orientation.signs 7 0xa453a385a3755384548354738753))).map Grid.toRows)
private def box1373_4_gram5_run0 : Option (Grid 12) := box1373_4_gram5_run0Rows.map Grid.ofRows
private theorem box1373_4_gram5_run0_eq : (box1373_4_gram1_right.bind (run row1373Orientation.signs 7 0xa453a385a3755384548354738753)) = box1373_4_gram5_run0 := by decide +kernel

private theorem box1373_4_gram5_run : box1373_4_gram1_right.bind (run row1373Orientation.signs 7 0xa453a385a3755384548354738753) = box1373_4_gram5_run0 :=
  box1373_4_gram5_run0_eq

private def box1373_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram5_run0 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box1373_4_gram5_left : Option (Grid 12) := box1373_4_gram5_leftRows.map Grid.ofRows
private theorem box1373_4_gram5_left_eq : splitChild? row1373Orientation.signs box1373_4_gram5_run0 0 0 0 5 (64837470614226) false = box1373_4_gram5_left := by decide +kernel

private def box1373_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram5_run0 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box1373_4_gram5_right : Option (Grid 12) := box1373_4_gram5_rightRows.map Grid.ofRows
private theorem box1373_4_gram5_right_eq : splitChild? row1373Orientation.signs box1373_4_gram5_run0 0 0 0 5 (64837470614226) true = box1373_4_gram5_right := by decide +kernel

private def box1373_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram5_left.bind (run row1373Orientation.signs 8 0xa18682a58175a174a453a281547150217150215061205021215082a5a18261526032a28150212150321082a58175a174a281502171502150502121508175a17450217150215050212150712050212150))).map Grid.toRows)
private def box1373_4_gram6_run0 : Option (Grid 12) := box1373_4_gram6_run0Rows.map Grid.ofRows
private theorem box1373_4_gram6_run0_eq : (box1373_4_gram5_left.bind (run row1373Orientation.signs 8 0xa18682a58175a174a453a281547150217150215061205021215082a5a18261526032a28150212150321082a58175a174a281502171502150502121508175a17450217150215050212150712050212150)) = box1373_4_gram6_run0 := by decide +kernel

private def box1373_4_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram6_run0.bind (run row1373Orientation.signs 8 0xa18682a58175a174a453a281547150217150215061205021215082a5a18261526032a28150212150321082a58175a174a281502171502150502121508175a174))).map Grid.toRows)
private def box1373_4_gram6_run8 : Option (Grid 12) := box1373_4_gram6_run8Rows.map Grid.ofRows
private theorem box1373_4_gram6_run8_eq : (box1373_4_gram6_run0.bind (run row1373Orientation.signs 8 0xa18682a58175a174a453a281547150217150215061205021215082a5a18261526032a28150212150321082a58175a174a281502171502150502121508175a174)) = box1373_4_gram6_run8 := by decide +kernel

private def box1373_4_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram6_run8.bind (run row1373Orientation.signs 8 0xa18682a58175a174a453a281547150217150215061205021215082a5a18261526032a28150212150321082a58175a174))).map Grid.toRows)
private def box1373_4_gram6_run16 : Option (Grid 12) := box1373_4_gram6_run16Rows.map Grid.ofRows
private theorem box1373_4_gram6_run16_eq : (box1373_4_gram6_run8.bind (run row1373Orientation.signs 8 0xa18682a58175a174a453a281547150217150215061205021215082a5a18261526032a28150212150321082a58175a174)) = box1373_4_gram6_run16 := by decide +kernel

private def box1373_4_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram6_run16.bind (run row1373Orientation.signs 8 0xa18682a58175a174a453a281547150217150215061205021215082a5a1826152))).map Grid.toRows)
private def box1373_4_gram6_run24 : Option (Grid 12) := box1373_4_gram6_run24Rows.map Grid.ofRows
private theorem box1373_4_gram6_run24_eq : (box1373_4_gram6_run16.bind (run row1373Orientation.signs 8 0xa18682a58175a174a453a281547150217150215061205021215082a5a1826152)) = box1373_4_gram6_run24 := by decide +kernel

private def box1373_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram6_run24.bind (run row1373Orientation.signs 8 0xa18682a58175a174a453a28154715021))).map Grid.toRows)
private def box1373_4_gram6_run32 : Option (Grid 12) := box1373_4_gram6_run32Rows.map Grid.ofRows
private theorem box1373_4_gram6_run32_eq : (box1373_4_gram6_run24.bind (run row1373Orientation.signs 8 0xa18682a58175a174a453a28154715021)) = box1373_4_gram6_run32 := by decide +kernel

private theorem box1373_4_gram6_run : box1373_4_gram5_left.bind (run row1373Orientation.signs 40 0xa18682a58175a174a453a281547150217150215061205021215082a5a18261526032a28150212150321082a58175a174a281502171502150502121508175a17450217150215050212150712050212150) = box1373_4_gram6_run32 :=
  run_from_eq row1373Orientation.signs 8 32 0xa18682a58175a174a453a281547150217150215061205021215082a5a18261526032a28150212150321082a58175a174a281502171502150502121508175a17450217150215050212150712050212150 box1373_4_gram6_run0_eq (run_from_eq row1373Orientation.signs 8 24 0xa18682a58175a174a453a281547150217150215061205021215082a5a18261526032a28150212150321082a58175a174a281502171502150502121508175a174 box1373_4_gram6_run8_eq (run_from_eq row1373Orientation.signs 8 16 0xa18682a58175a174a453a281547150217150215061205021215082a5a18261526032a28150212150321082a58175a174 box1373_4_gram6_run16_eq (run_from_eq row1373Orientation.signs 8 8 0xa18682a58175a174a453a281547150217150215061205021215082a5a1826152 box1373_4_gram6_run24_eq (box1373_4_gram6_run32_eq))))

private def box1373_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram6_run32 0 0 3 5 (-74772481585774) false).map Grid.toRows)
private def box1373_4_gram6_left : Option (Grid 12) := box1373_4_gram6_leftRows.map Grid.ofRows
private theorem box1373_4_gram6_left_eq : splitChild? row1373Orientation.signs box1373_4_gram6_run32 0 0 3 5 (-74772481585774) false = box1373_4_gram6_left := by decide +kernel

private def box1373_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram6_run32 0 0 3 5 (-74772481585774) true).map Grid.toRows)
private def box1373_4_gram6_right : Option (Grid 12) := box1373_4_gram6_rightRows.map Grid.ofRows
private theorem box1373_4_gram6_right_eq : splitChild? row1373Orientation.signs box1373_4_gram6_run32 0 0 3 5 (-74772481585774) true = box1373_4_gram6_right := by decide +kernel

private def box1373_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram6_left.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281803140315021547071502150321076a840a7a48782a5817531758075a1748753a453a062a052a2815471502171502150))).map Grid.toRows)
private def box1373_4_gram7_run0 : Option (Grid 12) := box1373_4_gram7_run0Rows.map Grid.ofRows
private theorem box1373_4_gram7_run0_eq : (box1373_4_gram6_left.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281803140315021547071502150321076a840a7a48782a5817531758075a1748753a453a062a052a2815471502171502150)) = box1373_4_gram7_run0 := by decide +kernel

private def box1373_4_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram7_run0.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281803140315021547071502150321076a840a7a48782a5817531758075a1748753))).map Grid.toRows)
private def box1373_4_gram7_run8 : Option (Grid 12) := box1373_4_gram7_run8Rows.map Grid.ofRows
private theorem box1373_4_gram7_run8_eq : (box1373_4_gram7_run0.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281803140315021547071502150321076a840a7a48782a5817531758075a1748753)) = box1373_4_gram7_run8 := by decide +kernel

private def box1373_4_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram7_run8.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281803140315021547071502150321076a8))).map Grid.toRows)
private def box1373_4_gram7_run16 : Option (Grid 12) := box1373_4_gram7_run16Rows.map Grid.ofRows
private theorem box1373_4_gram7_run16_eq : (box1373_4_gram7_run8.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281803140315021547071502150321076a8)) = box1373_4_gram7_run16 := by decide +kernel

private def box1373_4_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram7_run16.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281))).map Grid.toRows)
private def box1373_4_gram7_run24 : Option (Grid 12) := box1373_4_gram7_run24Rows.map Grid.ofRows
private theorem box1373_4_gram7_run24_eq : (box1373_4_gram7_run16.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281)) = box1373_4_gram7_run24 := by decide +kernel

private def box1373_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram7_run24.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a5))).map Grid.toRows)
private def box1373_4_gram7_run32 : Option (Grid 12) := box1373_4_gram7_run32Rows.map Grid.ofRows
private theorem box1373_4_gram7_run32_eq : (box1373_4_gram7_run24.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a5)) = box1373_4_gram7_run32 := by decide +kernel

private def box1373_4_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram7_run32.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470))).map Grid.toRows)
private def box1373_4_gram7_run40 : Option (Grid 12) := box1373_4_gram7_run40Rows.map Grid.ofRows
private theorem box1373_4_gram7_run40_eq : (box1373_4_gram7_run32.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470)) = box1373_4_gram7_run40 := by decide +kernel

private def box1373_4_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram7_run40.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a186))).map Grid.toRows)
private def box1373_4_gram7_run48 : Option (Grid 12) := box1373_4_gram7_run48Rows.map Grid.ofRows
private theorem box1373_4_gram7_run48_eq : (box1373_4_gram7_run40.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a186)) = box1373_4_gram7_run48 := by decide +kernel

private def box1373_4_gram7_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram7_run48.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021))).map Grid.toRows)
private def box1373_4_gram7_run56 : Option (Grid 12) := box1373_4_gram7_run56Rows.map Grid.ofRows
private theorem box1373_4_gram7_run56_eq : (box1373_4_gram7_run48.bind (run row1373Orientation.signs 8 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021)) = box1373_4_gram7_run56 := by decide +kernel

private def box1373_4_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram7_run56.bind (run row1373Orientation.signs 6 0xa65165a0a570a15065206120))).map Grid.toRows)
private def box1373_4_gram7_run64 : Option (Grid 12) := box1373_4_gram7_run64Rows.map Grid.ofRows
private theorem box1373_4_gram7_run64_eq : (box1373_4_gram7_run56.bind (run row1373Orientation.signs 6 0xa65165a0a570a15065206120)) = box1373_4_gram7_run64 := by decide +kernel

private theorem box1373_4_gram7_run : box1373_4_gram6_left.bind (run row1373Orientation.signs 70 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281803140315021547071502150321076a840a7a48782a5817531758075a1748753a453a062a052a2815471502171502150) = box1373_4_gram7_run64 :=
  run_from_eq row1373Orientation.signs 8 62 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281803140315021547071502150321076a840a7a48782a5817531758075a1748753a453a062a052a2815471502171502150 box1373_4_gram7_run0_eq (run_from_eq row1373Orientation.signs 8 54 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281803140315021547071502150321076a840a7a48782a5817531758075a1748753 box1373_4_gram7_run8_eq (run_from_eq row1373Orientation.signs 8 46 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281803140315021547071502150321076a8 box1373_4_gram7_run16_eq (run_from_eq row1373Orientation.signs 8 38 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281 box1373_4_gram7_run24_eq (run_from_eq row1373Orientation.signs 8 30 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a5 box1373_4_gram7_run32_eq (run_from_eq row1373Orientation.signs 8 22 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470 box1373_4_gram7_run40_eq (run_from_eq row1373Orientation.signs 8 14 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a186 box1373_4_gram7_run48_eq (run_from_eq row1373Orientation.signs 8 6 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021 box1373_4_gram7_run56_eq (box1373_4_gram7_run64_eq))))))))

def box1373_4_gram7 : Tree 12 := .close 70 0xa65165a0a570a1506520612061a860a7a174a873a0636032a0515021a450a35071502150541040a732a6a1868175a174a354a054a062a28150215470a4508250715021506120541040a782a58175a174a05470838053a0626032a281803140315021547071502150321076a840a7a48782a5817531758075a1748753a453a062a052a2815471502171502150
private theorem box1373_4_gram7_checked : box1373_4_gram7.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box1373_4_gram7_run (by decide +kernel)

private def box1373_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram6_right.bind (run row1373Orientation.signs 6 0xa362a351a2513251a5313150))).map Grid.toRows)
private def box1373_4_gram8_run0 : Option (Grid 12) := box1373_4_gram8_run0Rows.map Grid.ofRows
private theorem box1373_4_gram8_run0_eq : (box1373_4_gram6_right.bind (run row1373Orientation.signs 6 0xa362a351a2513251a5313150)) = box1373_4_gram8_run0 := by decide +kernel

private theorem box1373_4_gram8_run : box1373_4_gram6_right.bind (run row1373Orientation.signs 6 0xa362a351a2513251a5313150) = box1373_4_gram8_run0 :=
  box1373_4_gram8_run0_eq

def box1373_4_gram8 : Tree 12 := .close 6 0xa362a351a2513251a5313150
private theorem box1373_4_gram8_checked : box1373_4_gram8.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box1373_4_gram8_run (by decide +kernel)

def box1373_4_gram6 : Tree 12 := .split 40 0xa18682a58175a174a453a281547150217150215061205021215082a5a18261526032a28150212150321082a58175a174a281502171502150502121508175a17450217150215050212150712050212150 3 5 (-74772481585774) box1373_4_gram7 box1373_4_gram8
private theorem box1373_4_gram6_checked : box1373_4_gram6.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box1373_4_gram6_run box1373_4_gram6_left_eq box1373_4_gram6_right_eq box1373_4_gram7_checked box1373_4_gram8_checked

private theorem box1373_4_gram9_run : box1373_4_gram5_right.bind (run row1373Orientation.signs 0 0x0) = box1373_4_gram5_right :=
  run_from_zero row1373Orientation.signs 0 box1373_4_gram5_right

private def box1373_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram5_right 0 0 3 5 (-74501989594620) false).map Grid.toRows)
private def box1373_4_gram9_left : Option (Grid 12) := box1373_4_gram9_leftRows.map Grid.ofRows
private theorem box1373_4_gram9_left_eq : splitChild? row1373Orientation.signs box1373_4_gram5_right 0 0 3 5 (-74501989594620) false = box1373_4_gram9_left := by decide +kernel

private def box1373_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram5_right 0 0 3 5 (-74501989594620) true).map Grid.toRows)
private def box1373_4_gram9_right : Option (Grid 12) := box1373_4_gram9_rightRows.map Grid.ofRows
private theorem box1373_4_gram9_right_eq : splitChild? row1373Orientation.signs box1373_4_gram5_right 0 0 3 5 (-74501989594620) true = box1373_4_gram9_right := by decide +kernel

private def box1373_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram9_left.bind (run row1373Orientation.signs 8 0x406364304063643064a776a8a487a1948753a4536053))).map Grid.toRows)
private def box1373_4_gram10_run0 : Option (Grid 12) := box1373_4_gram10_run0Rows.map Grid.ofRows
private theorem box1373_4_gram10_run0_eq : (box1373_4_gram9_left.bind (run row1373Orientation.signs 8 0x406364304063643064a776a8a487a1948753a4536053)) = box1373_4_gram10_run0 := by decide +kernel

private def box1373_4_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram10_run0.bind (run row1373Orientation.signs 3 0x406364304063))).map Grid.toRows)
private def box1373_4_gram10_run8 : Option (Grid 12) := box1373_4_gram10_run8Rows.map Grid.ofRows
private theorem box1373_4_gram10_run8_eq : (box1373_4_gram10_run0.bind (run row1373Orientation.signs 3 0x406364304063)) = box1373_4_gram10_run8 := by decide +kernel

private theorem box1373_4_gram10_run : box1373_4_gram9_left.bind (run row1373Orientation.signs 11 0x406364304063643064a776a8a487a1948753a4536053) = box1373_4_gram10_run8 :=
  run_from_eq row1373Orientation.signs 8 3 0x406364304063643064a776a8a487a1948753a4536053 box1373_4_gram10_run0_eq (box1373_4_gram10_run8_eq)

private def box1373_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram10_run8 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box1373_4_gram10_left : Option (Grid 12) := box1373_4_gram10_leftRows.map Grid.ofRows
private theorem box1373_4_gram10_left_eq : splitChild? row1373Orientation.signs box1373_4_gram10_run8 0 0 0 5 (88303735957384) false = box1373_4_gram10_left := by decide +kernel

private def box1373_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram10_run8 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box1373_4_gram10_right : Option (Grid 12) := box1373_4_gram10_rightRows.map Grid.ofRows
private theorem box1373_4_gram10_right_eq : splitChild? row1373Orientation.signs box1373_4_gram10_run8 0 0 0 5 (88303735957384) true = box1373_4_gram10_right := by decide +kernel

private def box1373_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram10_left.bind (run row1373Orientation.signs 4 0x71507120a0752150))).map Grid.toRows)
private def box1373_4_gram11_run0 : Option (Grid 12) := box1373_4_gram11_run0Rows.map Grid.ofRows
private theorem box1373_4_gram11_run0_eq : (box1373_4_gram10_left.bind (run row1373Orientation.signs 4 0x71507120a0752150)) = box1373_4_gram11_run0 := by decide +kernel

private theorem box1373_4_gram11_run : box1373_4_gram10_left.bind (run row1373Orientation.signs 4 0x71507120a0752150) = box1373_4_gram11_run0 :=
  box1373_4_gram11_run0_eq

private def box1373_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram11_run0 0 0 3 5 (-95262538762304) false).map Grid.toRows)
private def box1373_4_gram11_left : Option (Grid 12) := box1373_4_gram11_leftRows.map Grid.ofRows
private theorem box1373_4_gram11_left_eq : splitChild? row1373Orientation.signs box1373_4_gram11_run0 0 0 3 5 (-95262538762304) false = box1373_4_gram11_left := by decide +kernel

private def box1373_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row1373Orientation.signs box1373_4_gram11_run0 0 0 3 5 (-95262538762304) true).map Grid.toRows)
private def box1373_4_gram11_right : Option (Grid 12) := box1373_4_gram11_rightRows.map Grid.ofRows
private theorem box1373_4_gram11_right_eq : splitChild? row1373Orientation.signs box1373_4_gram11_run0 0 0 3 5 (-95262538762304) true = box1373_4_gram11_right := by decide +kernel

private def box1373_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram11_left.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861a870612060a780a58175a1747183a051a1868175a17471838673a063612076a8a487817531758075a365875376536053))).map Grid.toRows)
private def box1373_4_gram12_run0 : Option (Grid 12) := box1373_4_gram12_run0Rows.map Grid.ofRows
private theorem box1373_4_gram12_run0_eq : (box1373_4_gram11_left.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861a870612060a780a58175a1747183a051a1868175a17471838673a063612076a8a487817531758075a365875376536053)) = box1373_4_gram12_run0 := by decide +kernel

private def box1373_4_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram12_run0.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861a870612060a780a58175a1747183a051a1868175a17471838673a063612076a8))).map Grid.toRows)
private def box1373_4_gram12_run8 : Option (Grid 12) := box1373_4_gram12_run8Rows.map Grid.ofRows
private theorem box1373_4_gram12_run8_eq : (box1373_4_gram12_run0.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861a870612060a780a58175a1747183a051a1868175a17471838673a063612076a8)) = box1373_4_gram12_run8 := by decide +kernel

private def box1373_4_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram12_run8.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861a870612060a780a58175a1747183a051))).map Grid.toRows)
private def box1373_4_gram12_run16 : Option (Grid 12) := box1373_4_gram12_run16Rows.map Grid.ofRows
private theorem box1373_4_gram12_run16_eq : (box1373_4_gram12_run8.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861a870612060a780a58175a1747183a051)) = box1373_4_gram12_run16 := by decide +kernel

private def box1373_4_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram12_run16.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861))).map Grid.toRows)
private def box1373_4_gram12_run24 : Option (Grid 12) := box1373_4_gram12_run24Rows.map Grid.ofRows
private theorem box1373_4_gram12_run24_eq : (box1373_4_gram12_run16.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861)) = box1373_4_gram12_run24 := by decide +kernel

private def box1373_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram12_run24.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673))).map Grid.toRows)
private def box1373_4_gram12_run32 : Option (Grid 12) := box1373_4_gram12_run32Rows.map Grid.ofRows
private theorem box1373_4_gram12_run32_eq : (box1373_4_gram12_run24.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673)) = box1373_4_gram12_run32 := by decide +kernel

private def box1373_4_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram12_run32.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a5a062a861a251))).map Grid.toRows)
private def box1373_4_gram12_run40 : Option (Grid 12) := box1373_4_gram12_run40Rows.map Grid.ofRows
private theorem box1373_4_gram12_run40_eq : (box1373_4_gram12_run32.bind (run row1373Orientation.signs 8 0x605265a165a0a150612060a7a08680a5a062a861a251)) = box1373_4_gram12_run40 := by decide +kernel

private def box1373_4_gram12_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram12_run40.bind (run row1373Orientation.signs 3 0x605265a165a0))).map Grid.toRows)
private def box1373_4_gram12_run48 : Option (Grid 12) := box1373_4_gram12_run48Rows.map Grid.ofRows
private theorem box1373_4_gram12_run48_eq : (box1373_4_gram12_run40.bind (run row1373Orientation.signs 3 0x605265a165a0)) = box1373_4_gram12_run48 := by decide +kernel

private theorem box1373_4_gram12_run : box1373_4_gram11_left.bind (run row1373Orientation.signs 51 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861a870612060a780a58175a1747183a051a1868175a17471838673a063612076a8a487817531758075a365875376536053) = box1373_4_gram12_run48 :=
  run_from_eq row1373Orientation.signs 8 43 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861a870612060a780a58175a1747183a051a1868175a17471838673a063612076a8a487817531758075a365875376536053 box1373_4_gram12_run0_eq (run_from_eq row1373Orientation.signs 8 35 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861a870612060a780a58175a1747183a051a1868175a17471838673a063612076a8 box1373_4_gram12_run8_eq (run_from_eq row1373Orientation.signs 8 27 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861a870612060a780a58175a1747183a051 box1373_4_gram12_run16_eq (run_from_eq row1373Orientation.signs 8 19 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861 box1373_4_gram12_run24_eq (run_from_eq row1373Orientation.signs 8 11 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673 box1373_4_gram12_run32_eq (run_from_eq row1373Orientation.signs 8 3 0x605265a165a0a150612060a7a08680a5a062a861a251 box1373_4_gram12_run40_eq (box1373_4_gram12_run48_eq))))))

def box1373_4_gram12 : Tree 12 := .close 51 0x605265a165a0a150612060a7a08680a5a062a861a251a051612061a860a7a186a265a1748673a062a251a05176a865a8a487a186a861a870612060a780a58175a1747183a051a1868175a17471838673a063612076a8a487817531758075a365875376536053
private theorem box1373_4_gram12_checked : box1373_4_gram12.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box1373_4_gram12_run (by decide +kernel)

private def box1373_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram11_right.bind (run row1373Orientation.signs 4 0x908797a4a4878753))).map Grid.toRows)
private def box1373_4_gram13_run0 : Option (Grid 12) := box1373_4_gram13_run0Rows.map Grid.ofRows
private theorem box1373_4_gram13_run0_eq : (box1373_4_gram11_right.bind (run row1373Orientation.signs 4 0x908797a4a4878753)) = box1373_4_gram13_run0 := by decide +kernel

private theorem box1373_4_gram13_run : box1373_4_gram11_right.bind (run row1373Orientation.signs 4 0x908797a4a4878753) = box1373_4_gram13_run0 :=
  box1373_4_gram13_run0_eq

def box1373_4_gram13 : Tree 12 := .close 4 0x908797a4a4878753
private theorem box1373_4_gram13_checked : box1373_4_gram13.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box1373_4_gram13_run (by decide +kernel)

def box1373_4_gram11 : Tree 12 := .split 4 0x71507120a0752150 3 5 (-95262538762304) box1373_4_gram12 box1373_4_gram13
private theorem box1373_4_gram11_checked : box1373_4_gram11.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box1373_4_gram11_run box1373_4_gram11_left_eq box1373_4_gram11_right_eq box1373_4_gram12_checked box1373_4_gram13_checked

private def box1373_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram10_right.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5a174a354a0544063a453a281405154704270715064307120541082a5a084406380536053a072a2814051547021506430))).map Grid.toRows)
private def box1373_4_gram14_run0 : Option (Grid 12) := box1373_4_gram14_run0Rows.map Grid.ofRows
private theorem box1373_4_gram14_run0_eq : (box1373_4_gram10_right.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5a174a354a0544063a453a281405154704270715064307120541082a5a084406380536053a072a2814051547021506430)) = box1373_4_gram14_run0 := by decide +kernel

private def box1373_4_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram14_run0.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5a174a354a0544063a453a281405154704270715064307120541082a5a0844063))).map Grid.toRows)
private def box1373_4_gram14_run8 : Option (Grid 12) := box1373_4_gram14_run8Rows.map Grid.ofRows
private theorem box1373_4_gram14_run8_eq : (box1373_4_gram14_run0.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5a174a354a0544063a453a281405154704270715064307120541082a5a0844063)) = box1373_4_gram14_run8 := by decide +kernel

private def box1373_4_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram14_run8.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5a174a354a0544063a453a28140515470))).map Grid.toRows)
private def box1373_4_gram14_run16 : Option (Grid 12) := box1373_4_gram14_run16Rows.map Grid.ofRows
private theorem box1373_4_gram14_run16_eq : (box1373_4_gram14_run8.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5a174a354a0544063a453a28140515470)) = box1373_4_gram14_run16 := by decide +kernel

private def box1373_4_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram14_run16.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5))).map Grid.toRows)
private def box1373_4_gram14_run24 : Option (Grid 12) := box1373_4_gram14_run24Rows.map Grid.ofRows
private theorem box1373_4_gram14_run24_eq : (box1373_4_gram14_run16.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5)) = box1373_4_gram14_run24 := by decide +kernel

private def box1373_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram14_run24.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354))).map Grid.toRows)
private def box1373_4_gram14_run32 : Option (Grid 12) := box1373_4_gram14_run32Rows.map Grid.ofRows
private theorem box1373_4_gram14_run32_eq : (box1373_4_gram14_run24.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354)) = box1373_4_gram14_run32 := by decide +kernel

private def box1373_4_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram14_run32.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a1503140))).map Grid.toRows)
private def box1373_4_gram14_run40 : Option (Grid 12) := box1373_4_gram14_run40Rows.map Grid.ofRows
private theorem box1373_4_gram14_run40_eq : (box1373_4_gram14_run32.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a1503140)) = box1373_4_gram14_run40 := by decide +kernel

private def box1373_4_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram14_run40.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381))).map Grid.toRows)
private def box1373_4_gram14_run48 : Option (Grid 12) := box1373_4_gram14_run48Rows.map Grid.ofRows
private theorem box1373_4_gram14_run48_eq : (box1373_4_gram14_run40.bind (run row1373Orientation.signs 8 0x20a660a5a265a06565a4a284a564a873a4636043a381)) = box1373_4_gram14_run48 := by decide +kernel

private def box1373_4_gram14_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram14_run48.bind (run row1373Orientation.signs 3 0x20a660a5a265))).map Grid.toRows)
private def box1373_4_gram14_run56 : Option (Grid 12) := box1373_4_gram14_run56Rows.map Grid.ofRows
private theorem box1373_4_gram14_run56_eq : (box1373_4_gram14_run48.bind (run row1373Orientation.signs 3 0x20a660a5a265)) = box1373_4_gram14_run56 := by decide +kernel

private theorem box1373_4_gram14_run : box1373_4_gram10_right.bind (run row1373Orientation.signs 59 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5a174a354a0544063a453a281405154704270715064307120541082a5a084406380536053a072a2814051547021506430) = box1373_4_gram14_run56 :=
  run_from_eq row1373Orientation.signs 8 51 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5a174a354a0544063a453a281405154704270715064307120541082a5a084406380536053a072a2814051547021506430 box1373_4_gram14_run0_eq (run_from_eq row1373Orientation.signs 8 43 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5a174a354a0544063a453a281405154704270715064307120541082a5a0844063 box1373_4_gram14_run8_eq (run_from_eq row1373Orientation.signs 8 35 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5a174a354a0544063a453a28140515470 box1373_4_gram14_run16_eq (run_from_eq row1373Orientation.signs 8 27 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5 box1373_4_gram14_run24_eq (run_from_eq row1373Orientation.signs 8 19 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354 box1373_4_gram14_run32_eq (run_from_eq row1373Orientation.signs 8 11 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a1503140 box1373_4_gram14_run40_eq (run_from_eq row1373Orientation.signs 8 3 0x20a660a5a265a06565a4a284a564a873a4636043a381 box1373_4_gram14_run48_eq (box1373_4_gram14_run56_eq)))))))

def box1373_4_gram14 : Tree 12 := .close 59 0x20a660a5a265a06565a4a284a564a873a4636043a381a861546164514251a0518431a15031406520a1206120541043a7a174a074a354a4536043a062a28140515470541082a5a174a354a0544063a453a281405154704270715064307120541082a5a084406380536053a072a2814051547021506430
private theorem box1373_4_gram14_checked : box1373_4_gram14.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box1373_4_gram14_run (by decide +kernel)

def box1373_4_gram10 : Tree 12 := .split 11 0x406364304063643064a776a8a487a1948753a4536053 0 5 (88303735957384) box1373_4_gram11 box1373_4_gram14
private theorem box1373_4_gram10_checked : box1373_4_gram10.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box1373_4_gram10_run box1373_4_gram10_left_eq box1373_4_gram10_right_eq box1373_4_gram11_checked box1373_4_gram14_checked

private def box1373_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram9_right.bind (run row1373Orientation.signs 2 0x80748753))).map Grid.toRows)
private def box1373_4_gram15_run0 : Option (Grid 12) := box1373_4_gram15_run0Rows.map Grid.ofRows
private theorem box1373_4_gram15_run0_eq : (box1373_4_gram9_right.bind (run row1373Orientation.signs 2 0x80748753)) = box1373_4_gram15_run0 := by decide +kernel

private theorem box1373_4_gram15_run : box1373_4_gram9_right.bind (run row1373Orientation.signs 2 0x80748753) = box1373_4_gram15_run0 :=
  box1373_4_gram15_run0_eq

def box1373_4_gram15 : Tree 12 := .close 2 0x80748753
private theorem box1373_4_gram15_checked : box1373_4_gram15.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box1373_4_gram15_run (by decide +kernel)

def box1373_4_gram9 : Tree 12 := .split 0 0x0 3 5 (-74501989594620) box1373_4_gram10 box1373_4_gram15
private theorem box1373_4_gram9_checked : box1373_4_gram9.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box1373_4_gram9_run box1373_4_gram9_left_eq box1373_4_gram9_right_eq box1373_4_gram10_checked box1373_4_gram15_checked

def box1373_4_gram5 : Tree 12 := .split 7 0xa453a385a3755384548354738753 0 5 (64837470614226) box1373_4_gram6 box1373_4_gram9
private theorem box1373_4_gram5_checked : box1373_4_gram5.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box1373_4_gram5_run box1373_4_gram5_left_eq box1373_4_gram5_right_eq box1373_4_gram6_checked box1373_4_gram9_checked

def box1373_4_gram1 : Tree 12 := .split 0 0x0 3 5 (-116023087929988) box1373_4_gram2 box1373_4_gram5
private theorem box1373_4_gram1_checked : box1373_4_gram1.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box1373_4_gram1_run box1373_4_gram1_left_eq box1373_4_gram1_right_eq box1373_4_gram2_checked box1373_4_gram5_checked

private def box1373_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram0_right.bind (run row1373Orientation.signs 8 0xa08680a5a074a0638043604340515041a4805470a370a0637063406376436043643064a780a5a08460847643648064a780a5a084608376436480643080a5a495a075a3655384605240515470))).map Grid.toRows)
private def box1373_4_gram16_run0 : Option (Grid 12) := box1373_4_gram16_run0Rows.map Grid.ofRows
private theorem box1373_4_gram16_run0_eq : (box1373_4_gram0_right.bind (run row1373Orientation.signs 8 0xa08680a5a074a0638043604340515041a4805470a370a0637063406376436043643064a780a5a08460847643648064a780a5a084608376436480643080a5a495a075a3655384605240515470)) = box1373_4_gram16_run0 := by decide +kernel

private def box1373_4_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram16_run0.bind (run row1373Orientation.signs 8 0xa08680a5a074a0638043604340515041a4805470a370a0637063406376436043643064a780a5a08460847643648064a780a5a0846083764364806430))).map Grid.toRows)
private def box1373_4_gram16_run8 : Option (Grid 12) := box1373_4_gram16_run8Rows.map Grid.ofRows
private theorem box1373_4_gram16_run8_eq : (box1373_4_gram16_run0.bind (run row1373Orientation.signs 8 0xa08680a5a074a0638043604340515041a4805470a370a0637063406376436043643064a780a5a08460847643648064a780a5a0846083764364806430)) = box1373_4_gram16_run8 := by decide +kernel

private def box1373_4_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram16_run8.bind (run row1373Orientation.signs 8 0xa08680a5a074a0638043604340515041a4805470a370a0637063406376436043643064a780a5a08460847643))).map Grid.toRows)
private def box1373_4_gram16_run16 : Option (Grid 12) := box1373_4_gram16_run16Rows.map Grid.ofRows
private theorem box1373_4_gram16_run16_eq : (box1373_4_gram16_run8.bind (run row1373Orientation.signs 8 0xa08680a5a074a0638043604340515041a4805470a370a0637063406376436043643064a780a5a08460847643)) = box1373_4_gram16_run16 := by decide +kernel

private def box1373_4_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram16_run16.bind (run row1373Orientation.signs 8 0xa08680a5a074a0638043604340515041a4805470a370a06370634063))).map Grid.toRows)
private def box1373_4_gram16_run24 : Option (Grid 12) := box1373_4_gram16_run24Rows.map Grid.ofRows
private theorem box1373_4_gram16_run24_eq : (box1373_4_gram16_run16.bind (run row1373Orientation.signs 8 0xa08680a5a074a0638043604340515041a4805470a370a06370634063)) = box1373_4_gram16_run24 := by decide +kernel

private def box1373_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box1373_4_gram16_run24.bind (run row1373Orientation.signs 6 0xa08680a5a074a06380436043))).map Grid.toRows)
private def box1373_4_gram16_run32 : Option (Grid 12) := box1373_4_gram16_run32Rows.map Grid.ofRows
private theorem box1373_4_gram16_run32_eq : (box1373_4_gram16_run24.bind (run row1373Orientation.signs 6 0xa08680a5a074a06380436043)) = box1373_4_gram16_run32 := by decide +kernel

private theorem box1373_4_gram16_run : box1373_4_gram0_right.bind (run row1373Orientation.signs 38 0xa08680a5a074a0638043604340515041a4805470a370a0637063406376436043643064a780a5a08460847643648064a780a5a084608376436480643080a5a495a075a3655384605240515470) = box1373_4_gram16_run32 :=
  run_from_eq row1373Orientation.signs 8 30 0xa08680a5a074a0638043604340515041a4805470a370a0637063406376436043643064a780a5a08460847643648064a780a5a084608376436480643080a5a495a075a3655384605240515470 box1373_4_gram16_run0_eq (run_from_eq row1373Orientation.signs 8 22 0xa08680a5a074a0638043604340515041a4805470a370a0637063406376436043643064a780a5a08460847643648064a780a5a0846083764364806430 box1373_4_gram16_run8_eq (run_from_eq row1373Orientation.signs 8 14 0xa08680a5a074a0638043604340515041a4805470a370a0637063406376436043643064a780a5a08460847643 box1373_4_gram16_run16_eq (run_from_eq row1373Orientation.signs 8 6 0xa08680a5a074a0638043604340515041a4805470a370a06370634063 box1373_4_gram16_run24_eq (box1373_4_gram16_run32_eq))))

def box1373_4_gram16 : Tree 12 := .close 38 0xa08680a5a074a0638043604340515041a4805470a370a0637063406376436043643064a780a5a08460847643648064a780a5a084608376436480643080a5a495a075a3655384605240515470
private theorem box1373_4_gram16_checked : box1373_4_gram16.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box1373_4_gram16_run (by decide +kernel)

def box1373_4_gram0 : Tree 12 := .split 23 0x91439381a8658431403165a89586a285a865826591843184843165a8a865318465a8a185a8659143658284313180 0 5 (111770001300543) box1373_4_gram1 box1373_4_gram16
private theorem box1373_4_gram0_checked : box1373_4_gram0.checkToFrom row1373Orientation.signs (fun _ => false) box1373_4_start = true :=
  Tree.checkToFrom_split_eq box1373_4_gram0_run box1373_4_gram0_left_eq box1373_4_gram0_right_eq box1373_4_gram1_checked box1373_4_gram16_checked

def box1373_4 : CoherenceTree 12 := .box box1373_4_gram0

theorem box1373_4_checked : box1373_4.withAngles row1373Pattern row1373Orientation.signs row1373Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row1373Pattern) (s := row1373Orientation.signs) (cuts := row1373Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box1373_4_gram0)
    box1373_4_start_eq box1373_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

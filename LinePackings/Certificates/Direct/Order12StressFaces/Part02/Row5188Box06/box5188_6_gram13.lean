module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box06.Bounds

/-! # Gram checks for row 5188 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_6_gram13_run : box5188_6_gram1_right.bind (run row5188Orientation.signs 0 0x0) = box5188_6_gram1_right :=
  run_from_zero row5188Orientation.signs 0 box5188_6_gram1_right

private def box5188_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram1_right 0 0 2 9 (66641564686244) false).map Grid.toRows)
private def box5188_6_gram13_left : Option (Grid 12) := box5188_6_gram13_leftRows.map Grid.ofRows
private theorem box5188_6_gram13_left_eq : splitChild? row5188Orientation.signs box5188_6_gram1_right 0 0 2 9 (66641564686244) false = box5188_6_gram13_left := by decide +kernel

private def box5188_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram1_right 0 0 2 9 (66641564686244) true).map Grid.toRows)
private def box5188_6_gram13_right : Option (Grid 12) := box5188_6_gram13_rightRows.map Grid.ofRows
private theorem box5188_6_gram13_right_eq : splitChild? row5188Orientation.signs box5188_6_gram1_right 0 0 2 9 (66641564686244) true = box5188_6_gram13_right := by decide +kernel

private def box5188_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram13_left.bind (run row5188Orientation.signs 1 0x7295))).map Grid.toRows)
private def box5188_6_gram14_run0 : Option (Grid 12) := box5188_6_gram14_run0Rows.map Grid.ofRows
private theorem box5188_6_gram14_run0_eq : (box5188_6_gram13_left.bind (run row5188Orientation.signs 1 0x7295)) = box5188_6_gram14_run0 := by decide +kernel

private theorem box5188_6_gram14_run : box5188_6_gram13_left.bind (run row5188Orientation.signs 1 0x7295) = box5188_6_gram14_run0 :=
  box5188_6_gram14_run0_eq

private def box5188_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram14_run0 0 0 3 9 (-65088455757823) false).map Grid.toRows)
private def box5188_6_gram14_left : Option (Grid 12) := box5188_6_gram14_leftRows.map Grid.ofRows
private theorem box5188_6_gram14_left_eq : splitChild? row5188Orientation.signs box5188_6_gram14_run0 0 0 3 9 (-65088455757823) false = box5188_6_gram14_left := by decide +kernel

private def box5188_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram14_run0 0 0 3 9 (-65088455757823) true).map Grid.toRows)
private def box5188_6_gram14_right : Option (Grid 12) := box5188_6_gram14_rightRows.map Grid.ofRows
private theorem box5188_6_gram14_right_eq : splitChild? row5188Orientation.signs box5188_6_gram14_run0 0 0 3 9 (-65088455757823) true = box5188_6_gram14_right := by decide +kernel

private theorem box5188_6_gram15_run : box5188_6_gram14_left.bind (run row5188Orientation.signs 0 0x0) = box5188_6_gram14_left :=
  run_from_zero row5188Orientation.signs 0 box5188_6_gram14_left

private def box5188_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram14_left 0 0 2 3 (81195570124292) false).map Grid.toRows)
private def box5188_6_gram15_left : Option (Grid 12) := box5188_6_gram15_leftRows.map Grid.ofRows
private theorem box5188_6_gram15_left_eq : splitChild? row5188Orientation.signs box5188_6_gram14_left 0 0 2 3 (81195570124292) false = box5188_6_gram15_left := by decide +kernel

private def box5188_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram14_left 0 0 2 3 (81195570124292) true).map Grid.toRows)
private def box5188_6_gram15_right : Option (Grid 12) := box5188_6_gram15_rightRows.map Grid.ofRows
private theorem box5188_6_gram15_right_eq : splitChild? row5188Orientation.signs box5188_6_gram14_left 0 0 2 3 (81195570124292) true = box5188_6_gram15_right := by decide +kernel

private def box5188_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram15_left.bind (run row5188Orientation.signs 8 0x536221305120506232616521613021305120603232616130216390635192506296329132603232617230))).map Grid.toRows)
private def box5188_6_gram16_run0 : Option (Grid 12) := box5188_6_gram16_run0Rows.map Grid.ofRows
private theorem box5188_6_gram16_run0_eq : (box5188_6_gram15_left.bind (run row5188Orientation.signs 8 0x536221305120506232616521613021305120603232616130216390635192506296329132603232617230)) = box5188_6_gram16_run0 := by decide +kernel

private def box5188_6_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram16_run0.bind (run row5188Orientation.signs 8 0x5362213051205062326165216130213051206032326161302163))).map Grid.toRows)
private def box5188_6_gram16_run8 : Option (Grid 12) := box5188_6_gram16_run8Rows.map Grid.ofRows
private theorem box5188_6_gram16_run8_eq : (box5188_6_gram16_run0.bind (run row5188Orientation.signs 8 0x5362213051205062326165216130213051206032326161302163)) = box5188_6_gram16_run8 := by decide +kernel

private def box5188_6_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram16_run8.bind (run row5188Orientation.signs 5 0x53622130512050623261))).map Grid.toRows)
private def box5188_6_gram16_run16 : Option (Grid 12) := box5188_6_gram16_run16Rows.map Grid.ofRows
private theorem box5188_6_gram16_run16_eq : (box5188_6_gram16_run8.bind (run row5188Orientation.signs 5 0x53622130512050623261)) = box5188_6_gram16_run16 := by decide +kernel

private theorem box5188_6_gram16_run : box5188_6_gram15_left.bind (run row5188Orientation.signs 21 0x536221305120506232616521613021305120603232616130216390635192506296329132603232617230) = box5188_6_gram16_run16 :=
  run_from_eq row5188Orientation.signs 8 13 0x536221305120506232616521613021305120603232616130216390635192506296329132603232617230 box5188_6_gram16_run0_eq (run_from_eq row5188Orientation.signs 8 5 0x5362213051205062326165216130213051206032326161302163 box5188_6_gram16_run8_eq (box5188_6_gram16_run16_eq))

private def box5188_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram16_run16 0 0 2 9 (43352836386111) false).map Grid.toRows)
private def box5188_6_gram16_left : Option (Grid 12) := box5188_6_gram16_leftRows.map Grid.ofRows
private theorem box5188_6_gram16_left_eq : splitChild? row5188Orientation.signs box5188_6_gram16_run16 0 0 2 9 (43352836386111) false = box5188_6_gram16_left := by decide +kernel

private def box5188_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram16_run16 0 0 2 9 (43352836386111) true).map Grid.toRows)
private def box5188_6_gram16_right : Option (Grid 12) := box5188_6_gram16_rightRows.map Grid.ofRows
private theorem box5188_6_gram16_right_eq : splitChild? row5188Orientation.signs box5188_6_gram16_run16 0 0 2 9 (43352836386111) true = box5188_6_gram16_right := by decide +kernel

private def box5188_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram16_left.bind (run row5188Orientation.signs 8 0x615251326530539750627521652172957293519250929032))).map Grid.toRows)
private def box5188_6_gram17_run0 : Option (Grid 12) := box5188_6_gram17_run0Rows.map Grid.ofRows
private theorem box5188_6_gram17_run0_eq : (box5188_6_gram16_left.bind (run row5188Orientation.signs 8 0x615251326530539750627521652172957293519250929032)) = box5188_6_gram17_run0 := by decide +kernel

private def box5188_6_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram17_run0.bind (run row5188Orientation.signs 4 0x6152513265305397))).map Grid.toRows)
private def box5188_6_gram17_run8 : Option (Grid 12) := box5188_6_gram17_run8Rows.map Grid.ofRows
private theorem box5188_6_gram17_run8_eq : (box5188_6_gram17_run0.bind (run row5188Orientation.signs 4 0x6152513265305397)) = box5188_6_gram17_run8 := by decide +kernel

private theorem box5188_6_gram17_run : box5188_6_gram16_left.bind (run row5188Orientation.signs 12 0x615251326530539750627521652172957293519250929032) = box5188_6_gram17_run8 :=
  run_from_eq row5188Orientation.signs 8 4 0x615251326530539750627521652172957293519250929032 box5188_6_gram17_run0_eq (box5188_6_gram17_run8_eq)

def box5188_6_gram17 : Tree 12 := .close 12 0x615251326530539750627521652172957293519250929032
private theorem box5188_6_gram17_checked : box5188_6_gram17.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box5188_6_gram17_run (by decide +kernel)

private def box5188_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram16_right.bind (run row5188Orientation.signs 8 0x32977295729372437521432142707295713240317521432142907295429551635392519291329032))).map Grid.toRows)
private def box5188_6_gram18_run0 : Option (Grid 12) := box5188_6_gram18_run0Rows.map Grid.ofRows
private theorem box5188_6_gram18_run0_eq : (box5188_6_gram16_right.bind (run row5188Orientation.signs 8 0x32977295729372437521432142707295713240317521432142907295429551635392519291329032)) = box5188_6_gram18_run0 := by decide +kernel

private def box5188_6_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram18_run0.bind (run row5188Orientation.signs 8 0x329772957293724375214321427072957132403175214321))).map Grid.toRows)
private def box5188_6_gram18_run8 : Option (Grid 12) := box5188_6_gram18_run8Rows.map Grid.ofRows
private theorem box5188_6_gram18_run8_eq : (box5188_6_gram18_run0.bind (run row5188Orientation.signs 8 0x329772957293724375214321427072957132403175214321)) = box5188_6_gram18_run8 := by decide +kernel

private def box5188_6_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram18_run8.bind (run row5188Orientation.signs 4 0x3297729572937243))).map Grid.toRows)
private def box5188_6_gram18_run16 : Option (Grid 12) := box5188_6_gram18_run16Rows.map Grid.ofRows
private theorem box5188_6_gram18_run16_eq : (box5188_6_gram18_run8.bind (run row5188Orientation.signs 4 0x3297729572937243)) = box5188_6_gram18_run16 := by decide +kernel

private theorem box5188_6_gram18_run : box5188_6_gram16_right.bind (run row5188Orientation.signs 20 0x32977295729372437521432142707295713240317521432142907295429551635392519291329032) = box5188_6_gram18_run16 :=
  run_from_eq row5188Orientation.signs 8 12 0x32977295729372437521432142707295713240317521432142907295429551635392519291329032 box5188_6_gram18_run0_eq (run_from_eq row5188Orientation.signs 8 4 0x329772957293724375214321427072957132403175214321 box5188_6_gram18_run8_eq (box5188_6_gram18_run16_eq))

def box5188_6_gram18 : Tree 12 := .close 20 0x32977295729372437521432142707295713240317521432142907295429551635392519291329032
private theorem box5188_6_gram18_checked : box5188_6_gram18.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box5188_6_gram18_run (by decide +kernel)

def box5188_6_gram16 : Tree 12 := .split 21 0x536221305120506232616521613021305120603232616130216390635192506296329132603232617230 2 9 (43352836386111) box5188_6_gram17 box5188_6_gram18
private theorem box5188_6_gram16_checked : box5188_6_gram16.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box5188_6_gram16_run box5188_6_gram16_left_eq box5188_6_gram16_right_eq box5188_6_gram17_checked box5188_6_gram18_checked

private def box5188_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram15_right.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b26540316521432175404230213051203210539754925192509240314321754042302130321054925362506291329032603240316521432142305120403143214230613240314321423040314321423021304210321090635192506291326032403165214321213051204210321021303210429351922130))).map Grid.toRows)
private def box5188_6_gram19_run0 : Option (Grid 12) := box5188_6_gram19_run0Rows.map Grid.ofRows
private theorem box5188_6_gram19_run0_eq : (box5188_6_gram15_right.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b26540316521432175404230213051203210539754925192509240314321754042302130321054925362506291329032603240316521432142305120403143214230613240314321423040314321423021304210321090635192506291326032403165214321213051204210321021303210429351922130)) = box5188_6_gram19_run0 := by decide +kernel

private def box5188_6_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram19_run0.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b265403165214321754042302130512032105397549251925092403143217540423021303210549253625062913290326032403165214321423051204031432142306132403143214230403143214230213042103210906351925062913260324031652143212130))).map Grid.toRows)
private def box5188_6_gram19_run8 : Option (Grid 12) := box5188_6_gram19_run8Rows.map Grid.ofRows
private theorem box5188_6_gram19_run8_eq : (box5188_6_gram19_run0.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b265403165214321754042302130512032105397549251925092403143217540423021303210549253625062913290326032403165214321423051204031432142306132403143214230403143214230213042103210906351925062913260324031652143212130)) = box5188_6_gram19_run8 := by decide +kernel

private def box5188_6_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram19_run8.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b2654031652143217540423021305120321053975492519250924031432175404230213032105492536250629132903260324031652143214230512040314321423061324031432142304031432142302130421032109063))).map Grid.toRows)
private def box5188_6_gram19_run16 : Option (Grid 12) := box5188_6_gram19_run16Rows.map Grid.ofRows
private theorem box5188_6_gram19_run16_eq : (box5188_6_gram19_run8.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b2654031652143217540423021305120321053975492519250924031432175404230213032105492536250629132903260324031652143214230512040314321423061324031432142304031432142302130421032109063)) = box5188_6_gram19_run16 := by decide +kernel

private def box5188_6_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram19_run16.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b26540316521432175404230213051203210539754925192509240314321754042302130321054925362506291329032603240316521432142305120403143214230613240314321))).map Grid.toRows)
private def box5188_6_gram19_run24 : Option (Grid 12) := box5188_6_gram19_run24Rows.map Grid.ofRows
private theorem box5188_6_gram19_run24_eq : (box5188_6_gram19_run16.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b26540316521432175404230213051203210539754925192509240314321754042302130321054925362506291329032603240316521432142305120403143214230613240314321)) = box5188_6_gram19_run24 := by decide +kernel

private def box5188_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram19_run24.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b265403165214321754042302130512032105397549251925092403143217540423021303210549253625062913290326032403165214321))).map Grid.toRows)
private def box5188_6_gram19_run32 : Option (Grid 12) := box5188_6_gram19_run32Rows.map Grid.ofRows
private theorem box5188_6_gram19_run32_eq : (box5188_6_gram19_run24.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b265403165214321754042302130512032105397549251925092403143217540423021303210549253625062913290326032403165214321)) = box5188_6_gram19_run32 := by decide +kernel

private def box5188_6_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram19_run32.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b2654031652143217540423021305120321053975492519250924031432175404230213032105492))).map Grid.toRows)
private def box5188_6_gram19_run40 : Option (Grid 12) := box5188_6_gram19_run40Rows.map Grid.ofRows
private theorem box5188_6_gram19_run40_eq : (box5188_6_gram19_run32.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b2654031652143217540423021305120321053975492519250924031432175404230213032105492)) = box5188_6_gram19_run40 := by decide +kernel

private def box5188_6_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram19_run40.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b26540316521432175404230213051203210539754925192))).map Grid.toRows)
private def box5188_6_gram19_run48 : Option (Grid 12) := box5188_6_gram19_run48Rows.map Grid.ofRows
private theorem box5188_6_gram19_run48_eq : (box5188_6_gram19_run40.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b26540316521432175404230213051203210539754925192)) = box5188_6_gram19_run48 := by decide +kernel

private def box5188_6_gram19_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram19_run48.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b265403165214321))).map Grid.toRows)
private def box5188_6_gram19_run56 : Option (Grid 12) := box5188_6_gram19_run56Rows.map Grid.ofRows
private theorem box5188_6_gram19_run56_eq : (box5188_6_gram19_run48.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b265403165214321)) = box5188_6_gram19_run56 := by decide +kernel

private def box5188_6_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram19_run56.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293))).map Grid.toRows)
private def box5188_6_gram19_run64 : Option (Grid 12) := box5188_6_gram19_run64Rows.map Grid.ofRows
private theorem box5188_6_gram19_run64_eq : (box5188_6_gram19_run56.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293)) = box5188_6_gram19_run64 := by decide +kernel

private def box5188_6_gram19_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram19_run64.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132))).map Grid.toRows)
private def box5188_6_gram19_run72 : Option (Grid 12) := box5188_6_gram19_run72Rows.map Grid.ofRows
private theorem box5188_6_gram19_run72_eq : (box5188_6_gram19_run64.bind (run row5188Orientation.signs 8 0xb365b194b4705397b065b793b293b163b06250629132)) = box5188_6_gram19_run72 := by decide +kernel

private def box5188_6_gram19_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram19_run72.bind (run row5188Orientation.signs 3 0xb365b194b470))).map Grid.toRows)
private def box5188_6_gram19_run80 : Option (Grid 12) := box5188_6_gram19_run80Rows.map Grid.ofRows
private theorem box5188_6_gram19_run80_eq : (box5188_6_gram19_run72.bind (run row5188Orientation.signs 3 0xb365b194b470)) = box5188_6_gram19_run80 := by decide +kernel

private theorem box5188_6_gram19_run : box5188_6_gram15_right.bind (run row5188Orientation.signs 83 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b26540316521432175404230213051203210539754925192509240314321754042302130321054925362506291329032603240316521432142305120403143214230613240314321423040314321423021304210321090635192506291326032403165214321213051204210321021303210429351922130) = box5188_6_gram19_run80 :=
  run_from_eq row5188Orientation.signs 8 75 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b26540316521432175404230213051203210539754925192509240314321754042302130321054925362506291329032603240316521432142305120403143214230613240314321423040314321423021304210321090635192506291326032403165214321213051204210321021303210429351922130 box5188_6_gram19_run0_eq (run_from_eq row5188Orientation.signs 8 67 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b265403165214321754042302130512032105397549251925092403143217540423021303210549253625062913290326032403165214321423051204031432142306132403143214230403143214230213042103210906351925062913260324031652143212130 box5188_6_gram19_run8_eq (run_from_eq row5188Orientation.signs 8 59 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b2654031652143217540423021305120321053975492519250924031432175404230213032105492536250629132903260324031652143214230512040314321423061324031432142304031432142302130421032109063 box5188_6_gram19_run16_eq (run_from_eq row5188Orientation.signs 8 51 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b26540316521432175404230213051203210539754925192509240314321754042302130321054925362506291329032603240316521432142305120403143214230613240314321 box5188_6_gram19_run24_eq (run_from_eq row5188Orientation.signs 8 43 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b265403165214321754042302130512032105397549251925092403143217540423021303210549253625062913290326032403165214321 box5188_6_gram19_run32_eq (run_from_eq row5188Orientation.signs 8 35 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b2654031652143217540423021305120321053975492519250924031432175404230213032105492 box5188_6_gram19_run40_eq (run_from_eq row5188Orientation.signs 8 27 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b26540316521432175404230213051203210539754925192 box5188_6_gram19_run48_eq (run_from_eq row5188Orientation.signs 8 19 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b265403165214321 box5188_6_gram19_run56_eq (run_from_eq row5188Orientation.signs 8 11 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293 box5188_6_gram19_run64_eq (run_from_eq row5188Orientation.signs 8 3 0xb365b194b4705397b065b793b293b163b06250629132 box5188_6_gram19_run72_eq (box5188_6_gram19_run80_eq))))))))))

private def box5188_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram19_run80 0 0 2 9 (43352836386111) false).map Grid.toRows)
private def box5188_6_gram19_left : Option (Grid 12) := box5188_6_gram19_leftRows.map Grid.ofRows
private theorem box5188_6_gram19_left_eq : splitChild? row5188Orientation.signs box5188_6_gram19_run80 0 0 2 9 (43352836386111) false = box5188_6_gram19_left := by decide +kernel

private def box5188_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram19_run80 0 0 2 9 (43352836386111) true).map Grid.toRows)
private def box5188_6_gram19_right : Option (Grid 12) := box5188_6_gram19_rightRows.map Grid.ofRows
private theorem box5188_6_gram19_right_eq : splitChild? row5188Orientation.signs box5188_6_gram19_run80 0 0 2 9 (43352836386111) true = box5188_6_gram19_right := by decide +kernel

private def box5188_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram19_left.bind (run row5188Orientation.signs 5 0x31b2b392b192b152b261))).map Grid.toRows)
private def box5188_6_gram20_run0 : Option (Grid 12) := box5188_6_gram20_run0Rows.map Grid.ofRows
private theorem box5188_6_gram20_run0_eq : (box5188_6_gram19_left.bind (run row5188Orientation.signs 5 0x31b2b392b192b152b261)) = box5188_6_gram20_run0 := by decide +kernel

private theorem box5188_6_gram20_run : box5188_6_gram19_left.bind (run row5188Orientation.signs 5 0x31b2b392b192b152b261) = box5188_6_gram20_run0 :=
  box5188_6_gram20_run0_eq

def box5188_6_gram20 : Tree 12 := .close 5 0x31b2b392b192b152b261
private theorem box5188_6_gram20_checked : box5188_6_gram20.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box5188_6_gram20_run (by decide +kernel)

private def box5188_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram19_right.bind (run row5188Orientation.signs 8 0xb192b162b261b251b194b1529132b261))).map Grid.toRows)
private def box5188_6_gram21_run0 : Option (Grid 12) := box5188_6_gram21_run0Rows.map Grid.ofRows
private theorem box5188_6_gram21_run0_eq : (box5188_6_gram19_right.bind (run row5188Orientation.signs 8 0xb192b162b261b251b194b1529132b261)) = box5188_6_gram21_run0 := by decide +kernel

private theorem box5188_6_gram21_run : box5188_6_gram19_right.bind (run row5188Orientation.signs 8 0xb192b162b261b251b194b1529132b261) = box5188_6_gram21_run0 :=
  box5188_6_gram21_run0_eq

def box5188_6_gram21 : Tree 12 := .close 8 0xb192b162b261b251b194b1529132b261
private theorem box5188_6_gram21_checked : box5188_6_gram21.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box5188_6_gram21_run (by decide +kernel)

def box5188_6_gram19 : Tree 12 := .split 83 0xb365b194b4705397b065b793b293b163b06250629132613260324031432175404230b365b293549232105397b365b26540316521432175404230213051203210539754925192509240314321754042302130321054925362506291329032603240316521432142305120403143214230613240314321423040314321423021304210321090635192506291326032403165214321213051204210321021303210429351922130 2 9 (43352836386111) box5188_6_gram20 box5188_6_gram21
private theorem box5188_6_gram19_checked : box5188_6_gram19.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box5188_6_gram19_run box5188_6_gram19_left_eq box5188_6_gram19_right_eq box5188_6_gram20_checked box5188_6_gram21_checked

def box5188_6_gram15 : Tree 12 := .split 0 0x0 2 3 (81195570124292) box5188_6_gram16 box5188_6_gram19
private theorem box5188_6_gram15_checked : box5188_6_gram15.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box5188_6_gram15_run box5188_6_gram15_left_eq box5188_6_gram15_right_eq box5188_6_gram16_checked box5188_6_gram19_checked

private def box5188_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram14_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_6_gram22_run0 : Option (Grid 12) := box5188_6_gram22_run0Rows.map Grid.ofRows
private theorem box5188_6_gram22_run0_eq : (box5188_6_gram14_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_6_gram22_run0 := by decide +kernel

private theorem box5188_6_gram22_run : box5188_6_gram14_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_6_gram22_run0 :=
  box5188_6_gram22_run0_eq

private def box5188_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram22_run0 0 0 2 3 (81195570124292) false).map Grid.toRows)
private def box5188_6_gram22_left : Option (Grid 12) := box5188_6_gram22_leftRows.map Grid.ofRows
private theorem box5188_6_gram22_left_eq : splitChild? row5188Orientation.signs box5188_6_gram22_run0 0 0 2 3 (81195570124292) false = box5188_6_gram22_left := by decide +kernel

private def box5188_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram22_run0 0 0 2 3 (81195570124292) true).map Grid.toRows)
private def box5188_6_gram22_right : Option (Grid 12) := box5188_6_gram22_rightRows.map Grid.ofRows
private theorem box5188_6_gram22_right_eq : splitChild? row5188Orientation.signs box5188_6_gram22_run0 0 0 2 3 (81195570124292) true = box5188_6_gram22_right := by decide +kernel

private def box5188_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram22_left.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b19551945062965291326032326165216130213051205062603232616521613051205194216390635062963291326032326172302130))).map Grid.toRows)
private def box5188_6_gram23_run0 : Option (Grid 12) := box5188_6_gram23_run0Rows.map Grid.ofRows
private theorem box5188_6_gram23_run0_eq : (box5188_6_gram22_left.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b19551945062965291326032326165216130213051205062603232616521613051205194216390635062963291326032326172302130)) = box5188_6_gram23_run0 := by decide +kernel

private def box5188_6_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram23_run0.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b195519450629652913260323261652161302130512050626032326165216130512051942163))).map Grid.toRows)
private def box5188_6_gram23_run8 : Option (Grid 12) := box5188_6_gram23_run8Rows.map Grid.ofRows
private theorem box5188_6_gram23_run8_eq : (box5188_6_gram23_run0.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b195519450629652913260323261652161302130512050626032326165216130512051942163)) = box5188_6_gram23_run8 := by decide +kernel

private def box5188_6_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram23_run8.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b1955194506296529132603232616521613021305120))).map Grid.toRows)
private def box5188_6_gram23_run16 : Option (Grid 12) := box5188_6_gram23_run16Rows.map Grid.ofRows
private theorem box5188_6_gram23_run16_eq : (box5188_6_gram23_run8.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b1955194506296529132603232616521613021305120)) = box5188_6_gram23_run16 := by decide +kernel

private def box5188_6_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram23_run16.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b19551945062))).map Grid.toRows)
private def box5188_6_gram23_run24 : Option (Grid 12) := box5188_6_gram23_run24Rows.map Grid.ofRows
private theorem box5188_6_gram23_run24_eq : (box5188_6_gram23_run16.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b19551945062)) = box5188_6_gram23_run24 := by decide +kernel

private def box5188_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram23_run24.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b7935163719253623261))).map Grid.toRows)
private def box5188_6_gram23_run32 : Option (Grid 12) := box5188_6_gram23_run32Rows.map Grid.ofRows
private theorem box5188_6_gram23_run32_eq : (box5188_6_gram23_run24.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b7935163719253623261)) = box5188_6_gram23_run32 := by decide +kernel

private def box5188_6_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram23_run32.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b194519451639653536296529132603243713261))).map Grid.toRows)
private def box5188_6_gram23_run40 : Option (Grid 12) := box5188_6_gram23_run40Rows.map Grid.ofRows
private theorem box5188_6_gram23_run40_eq : (box5188_6_gram23_run32.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b194519451639653536296529132603243713261)) = box5188_6_gram23_run40 := by decide +kernel

private def box5188_6_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram23_run40.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b1945194))).map Grid.toRows)
private def box5188_6_gram23_run48 : Option (Grid 12) := box5188_6_gram23_run48Rows.map Grid.ofRows
private theorem box5188_6_gram23_run48_eq : (box5188_6_gram23_run40.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b1945194)) = box5188_6_gram23_run48 := by decide +kernel

private def box5188_6_gram23_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram23_run48.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b25140316521))).map Grid.toRows)
private def box5188_6_gram23_run56 : Option (Grid 12) := box5188_6_gram23_run56Rows.map Grid.ofRows
private theorem box5188_6_gram23_run56_eq : (box5188_6_gram23_run48.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b25140316521)) = box5188_6_gram23_run56 := by decide +kernel

private def box5188_6_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram23_run56.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b062))).map Grid.toRows)
private def box5188_6_gram23_run64 : Option (Grid 12) := box5188_6_gram23_run64Rows.map Grid.ofRows
private theorem box5188_6_gram23_run64_eq : (box5188_6_gram23_run56.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b062)) = box5188_6_gram23_run64 := by decide +kernel

private def box5188_6_gram23_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram23_run64.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b470))).map Grid.toRows)
private def box5188_6_gram23_run72 : Option (Grid 12) := box5188_6_gram23_run72Rows.map Grid.ofRows
private theorem box5188_6_gram23_run72_eq : (box5188_6_gram23_run64.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b470)) = box5188_6_gram23_run72 := by decide +kernel

private def box5188_6_gram23_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram23_run72.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165))).map Grid.toRows)
private def box5188_6_gram23_run80 : Option (Grid 12) := box5188_6_gram23_run80Rows.map Grid.ofRows
private theorem box5188_6_gram23_run80_eq : (box5188_6_gram23_run72.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165)) = box5188_6_gram23_run80 := by decide +kernel

private def box5188_6_gram23_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram23_run80.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b2))).map Grid.toRows)
private def box5188_6_gram23_run88 : Option (Grid 12) := box5188_6_gram23_run88Rows.map Grid.ofRows
private theorem box5188_6_gram23_run88_eq : (box5188_6_gram23_run80.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b2)) = box5188_6_gram23_run88 := by decide +kernel

private def box5188_6_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram23_run88.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261))).map Grid.toRows)
private def box5188_6_gram23_run96 : Option (Grid 12) := box5188_6_gram23_run96Rows.map Grid.ofRows
private theorem box5188_6_gram23_run96_eq : (box5188_6_gram23_run88.bind (run row5188Orientation.signs 8 0xb192b1626152913265b1b561b2613261)) = box5188_6_gram23_run96 := by decide +kernel

private theorem box5188_6_gram23_run : box5188_6_gram22_left.bind (run row5188Orientation.signs 104 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b19551945062965291326032326165216130213051205062603232616521613051205194216390635062963291326032326172302130) = box5188_6_gram23_run96 :=
  run_from_eq row5188Orientation.signs 8 96 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b19551945062965291326032326165216130213051205062603232616521613051205194216390635062963291326032326172302130 box5188_6_gram23_run0_eq (run_from_eq row5188Orientation.signs 8 88 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b195519450629652913260323261652161302130512050626032326165216130512051942163 box5188_6_gram23_run8_eq (run_from_eq row5188Orientation.signs 8 80 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b1955194506296529132603232616521613021305120 box5188_6_gram23_run16_eq (run_from_eq row5188Orientation.signs 8 72 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b19551945062 box5188_6_gram23_run24_eq (run_from_eq row5188Orientation.signs 8 64 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b7935163719253623261 box5188_6_gram23_run32_eq (run_from_eq row5188Orientation.signs 8 56 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b194519451639653536296529132603243713261 box5188_6_gram23_run40_eq (run_from_eq row5188Orientation.signs 8 48 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b1945194 box5188_6_gram23_run48_eq (run_from_eq row5188Orientation.signs 8 40 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b25140316521 box5188_6_gram23_run56_eq (run_from_eq row5188Orientation.signs 8 32 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b062 box5188_6_gram23_run64_eq (run_from_eq row5188Orientation.signs 8 24 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b470 box5188_6_gram23_run72_eq (run_from_eq row5188Orientation.signs 8 16 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165 box5188_6_gram23_run80_eq (run_from_eq row5188Orientation.signs 8 8 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b2 box5188_6_gram23_run88_eq (box5188_6_gram23_run96_eq))))))))))))

def box5188_6_gram23 : Tree 12 := .close 104 0xb192b1626152913265b1b561b2613261b251652151b661b5b165b194519491b251b29132b261b2516521b47051b6b165b065b194b7935163536250626521b4702130b365b065b793516350925362b06250629132903260323261b2514031652161302130b396b365b265b165b19451945163965353629652913260324371326165212130b487b79351637192536232616521613021305120b396b19551945062965291326032326165216130213051205062603232616521613051205194216390635062963291326032326172302130
private theorem box5188_6_gram23_checked : box5188_6_gram23.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box5188_6_gram23_run (by decide +kernel)

private def box5188_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram22_right.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521213051203210b265b1945194539250629132613260326521213051203210906351925062963221303210913260322130))).map Grid.toRows)
private def box5188_6_gram24_run0 : Option (Grid 12) := box5188_6_gram24_run0Rows.map Grid.ofRows
private theorem box5188_6_gram24_run0_eq : (box5188_6_gram22_right.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521213051203210b265b1945194539250629132613260326521213051203210906351925062963221303210913260322130)) = box5188_6_gram24_run0 := by decide +kernel

private def box5188_6_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run0.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521213051203210b265b19451945392506291326132603265212130512032109063))).map Grid.toRows)
private def box5188_6_gram24_run8 : Option (Grid 12) := box5188_6_gram24_run8Rows.map Grid.ofRows
private theorem box5188_6_gram24_run8_eq : (box5188_6_gram24_run0.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521213051203210b265b19451945392506291326132603265212130512032109063)) = box5188_6_gram24_run8 := by decide +kernel

private def box5188_6_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run8.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521213051203210b265b194519453925062))).map Grid.toRows)
private def box5188_6_gram24_run16 : Option (Grid 12) := box5188_6_gram24_run16Rows.map Grid.ofRows
private theorem box5188_6_gram24_run16_eq : (box5188_6_gram24_run8.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521213051203210b265b194519453925062)) = box5188_6_gram24_run16 := by decide +kernel

private def box5188_6_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run16.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521))).map Grid.toRows)
private def box5188_6_gram24_run24 : Option (Grid 12) := box5188_6_gram24_run24Rows.map Grid.ofRows
private theorem box5188_6_gram24_run24_eq : (box5188_6_gram24_run16.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521)) = box5188_6_gram24_run24 := by decide +kernel

private def box5188_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run24.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062))).map Grid.toRows)
private def box5188_6_gram24_run32 : Option (Grid 12) := box5188_6_gram24_run32Rows.map Grid.ofRows
private theorem box5188_6_gram24_run32_eq : (box5188_6_gram24_run24.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062)) = box5188_6_gram24_run32 := by decide +kernel

private def box5188_6_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run32.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290))).map Grid.toRows)
private def box5188_6_gram24_run40 : Option (Grid 12) := box5188_6_gram24_run40Rows.map Grid.ofRows
private theorem box5188_6_gram24_run40_eq : (box5188_6_gram24_run32.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290)) = box5188_6_gram24_run40 := by decide +kernel

private def box5188_6_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run40.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b0625062905291326132))).map Grid.toRows)
private def box5188_6_gram24_run48 : Option (Grid 12) := box5188_6_gram24_run48Rows.map Grid.ofRows
private theorem box5188_6_gram24_run48_eq : (box5188_6_gram24_run40.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b0625062905291326132)) = box5188_6_gram24_run48 := by decide +kernel

private def box5188_6_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run48.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293))).map Grid.toRows)
private def box5188_6_gram24_run56 : Option (Grid 12) := box5188_6_gram24_run56Rows.map Grid.ofRows
private theorem box5188_6_gram24_run56_eq : (box5188_6_gram24_run48.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293)) = box5188_6_gram24_run56 := by decide +kernel

private def box5188_6_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run56.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b19442514031652143215490))).map Grid.toRows)
private def box5188_6_gram24_run64 : Option (Grid 12) := box5188_6_gram24_run64Rows.map Grid.ofRows
private theorem box5188_6_gram24_run64_eq : (box5188_6_gram24_run56.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b19442514031652143215490)) = box5188_6_gram24_run64 := by decide +kernel

private def box5188_6_gram24_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run64.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265))).map Grid.toRows)
private def box5188_6_gram24_run72 : Option (Grid 12) := box5188_6_gram24_run72Rows.map Grid.ofRows
private theorem box5188_6_gram24_run72_eq : (box5188_6_gram24_run64.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265)) = box5188_6_gram24_run72 := by decide +kernel

private def box5188_6_gram24_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run72.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b0625062))).map Grid.toRows)
private def box5188_6_gram24_run80 : Option (Grid 12) := box5188_6_gram24_run80Rows.map Grid.ofRows
private theorem box5188_6_gram24_run80_eq : (box5188_6_gram24_run72.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b0625062)) = box5188_6_gram24_run80 := by decide +kernel

private def box5188_6_gram24_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run80.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b450))).map Grid.toRows)
private def box5188_6_gram24_run88 : Option (Grid 12) := box5188_6_gram24_run88Rows.map Grid.ofRows
private theorem box5188_6_gram24_run88_eq : (box5188_6_gram24_run80.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b450)) = box5188_6_gram24_run88 := by decide +kernel

private def box5188_6_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run88.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b062))).map Grid.toRows)
private def box5188_6_gram24_run96 : Option (Grid 12) := box5188_6_gram24_run96Rows.map Grid.ofRows
private theorem box5188_6_gram24_run96_eq : (box5188_6_gram24_run88.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b062)) = box5188_6_gram24_run96 := by decide +kernel

private def box5188_6_gram24_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run96.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b2516521))).map Grid.toRows)
private def box5188_6_gram24_run104 : Option (Grid 12) := box5188_6_gram24_run104Rows.map Grid.ofRows
private theorem box5188_6_gram24_run104_eq : (box5188_6_gram24_run96.bind (run row5188Orientation.signs 8 0x51b6b1945194915491b251b2b261b2516521)) = box5188_6_gram24_run104 := by decide +kernel

private def box5188_6_gram24_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram24_run104.bind (run row5188Orientation.signs 1 0x51b6))).map Grid.toRows)
private def box5188_6_gram24_run112 : Option (Grid 12) := box5188_6_gram24_run112Rows.map Grid.ofRows
private theorem box5188_6_gram24_run112_eq : (box5188_6_gram24_run104.bind (run row5188Orientation.signs 1 0x51b6)) = box5188_6_gram24_run112 := by decide +kernel

private theorem box5188_6_gram24_run : box5188_6_gram22_right.bind (run row5188Orientation.signs 113 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521213051203210b265b1945194539250629132613260326521213051203210906351925062963221303210913260322130) = box5188_6_gram24_run112 :=
  run_from_eq row5188Orientation.signs 8 105 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521213051203210b265b1945194539250629132613260326521213051203210906351925062963221303210913260322130 box5188_6_gram24_run0_eq (run_from_eq row5188Orientation.signs 8 97 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521213051203210b265b19451945392506291326132603265212130512032109063 box5188_6_gram24_run8_eq (run_from_eq row5188Orientation.signs 8 89 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521213051203210b265b194519453925062 box5188_6_gram24_run16_eq (run_from_eq row5188Orientation.signs 8 81 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521 box5188_6_gram24_run24_eq (run_from_eq row5188Orientation.signs 8 73 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062 box5188_6_gram24_run32_eq (run_from_eq row5188Orientation.signs 8 65 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290 box5188_6_gram24_run40_eq (run_from_eq row5188Orientation.signs 8 57 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b0625062905291326132 box5188_6_gram24_run48_eq (run_from_eq row5188Orientation.signs 8 49 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293 box5188_6_gram24_run56_eq (run_from_eq row5188Orientation.signs 8 41 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b19442514031652143215490 box5188_6_gram24_run64_eq (run_from_eq row5188Orientation.signs 8 33 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265 box5188_6_gram24_run72_eq (run_from_eq row5188Orientation.signs 8 25 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b0625062 box5188_6_gram24_run80_eq (run_from_eq row5188Orientation.signs 8 17 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b450 box5188_6_gram24_run88_eq (run_from_eq row5188Orientation.signs 8 9 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b062 box5188_6_gram24_run96_eq (run_from_eq row5188Orientation.signs 8 1 0x51b6b1945194915491b251b2b261b2516521 box5188_6_gram24_run104_eq (box5188_6_gram24_run112_eq))))))))))))))

def box5188_6_gram24 : Tree 12 := .close 113 0x51b6b1945194915491b251b2b261b25165215490b47051b6b165b065b1945194b06290529132b251403165214321b470b4504230213051203210b194b793b06250626032b25140314321b4504230b365b265b165b065b194425140316521432154904230213051203210b4875194b7934293539250925362b062506290529132613290326032b25142514031652143214290213051203210b365b265519253625062b1529052913261329032603242516521213051203210b265b1945194539250629132613260326521213051203210906351925062963221303210913260322130
private theorem box5188_6_gram24_checked : box5188_6_gram24.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box5188_6_gram24_run (by decide +kernel)

def box5188_6_gram22 : Tree 12 := .split 1 0x5397 2 3 (81195570124292) box5188_6_gram23 box5188_6_gram24
private theorem box5188_6_gram22_checked : box5188_6_gram22.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box5188_6_gram22_run box5188_6_gram22_left_eq box5188_6_gram22_right_eq box5188_6_gram23_checked box5188_6_gram24_checked

def box5188_6_gram14 : Tree 12 := .split 1 0x7295 3 9 (-65088455757823) box5188_6_gram15 box5188_6_gram22
private theorem box5188_6_gram14_checked : box5188_6_gram14.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box5188_6_gram14_run box5188_6_gram14_left_eq box5188_6_gram14_right_eq box5188_6_gram15_checked box5188_6_gram22_checked

private def box5188_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram13_right.bind (run row5188Orientation.signs 8 0x421040314321421040314321421072954295))).map Grid.toRows)
private def box5188_6_gram25_run0 : Option (Grid 12) := box5188_6_gram25_run0Rows.map Grid.ofRows
private theorem box5188_6_gram25_run0_eq : (box5188_6_gram13_right.bind (run row5188Orientation.signs 8 0x421040314321421040314321421072954295)) = box5188_6_gram25_run0 := by decide +kernel

private def box5188_6_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram25_run0.bind (run row5188Orientation.signs 1 0x4210))).map Grid.toRows)
private def box5188_6_gram25_run8 : Option (Grid 12) := box5188_6_gram25_run8Rows.map Grid.ofRows
private theorem box5188_6_gram25_run8_eq : (box5188_6_gram25_run0.bind (run row5188Orientation.signs 1 0x4210)) = box5188_6_gram25_run8 := by decide +kernel

private theorem box5188_6_gram25_run : box5188_6_gram13_right.bind (run row5188Orientation.signs 9 0x421040314321421040314321421072954295) = box5188_6_gram25_run8 :=
  run_from_eq row5188Orientation.signs 8 1 0x421040314321421040314321421072954295 box5188_6_gram25_run0_eq (box5188_6_gram25_run8_eq)

private def box5188_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram25_run8 0 0 3 9 (-65088455757823) false).map Grid.toRows)
private def box5188_6_gram25_left : Option (Grid 12) := box5188_6_gram25_leftRows.map Grid.ofRows
private theorem box5188_6_gram25_left_eq : splitChild? row5188Orientation.signs box5188_6_gram25_run8 0 0 3 9 (-65088455757823) false = box5188_6_gram25_left := by decide +kernel

private def box5188_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram25_run8 0 0 3 9 (-65088455757823) true).map Grid.toRows)
private def box5188_6_gram25_right : Option (Grid 12) := box5188_6_gram25_rightRows.map Grid.ofRows
private theorem box5188_6_gram25_right_eq : splitChild? row5188Orientation.signs box5188_6_gram25_run8 0 0 3 9 (-65088455757823) true = box5188_6_gram25_right := by decide +kernel

private def box5188_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram25_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_6_gram26_run0 : Option (Grid 12) := box5188_6_gram26_run0Rows.map Grid.ofRows
private theorem box5188_6_gram26_run0_eq : (box5188_6_gram25_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_6_gram26_run0 := by decide +kernel

private theorem box5188_6_gram26_run : box5188_6_gram25_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_6_gram26_run0 :=
  box5188_6_gram26_run0_eq

private def box5188_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram26_run0 0 0 2 3 (81195570124292) false).map Grid.toRows)
private def box5188_6_gram26_left : Option (Grid 12) := box5188_6_gram26_leftRows.map Grid.ofRows
private theorem box5188_6_gram26_left_eq : splitChild? row5188Orientation.signs box5188_6_gram26_run0 0 0 2 3 (81195570124292) false = box5188_6_gram26_left := by decide +kernel

private def box5188_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram26_run0 0 0 2 3 (81195570124292) true).map Grid.toRows)
private def box5188_6_gram26_right : Option (Grid 12) := box5188_6_gram26_rightRows.map Grid.ofRows
private theorem box5188_6_gram26_right_eq : splitChild? row5188Orientation.signs box5188_6_gram26_run0 0 0 2 3 (81195570124292) true = box5188_6_gram26_right := by decide +kernel

private def box5188_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram26_left.bind (run row5188Orientation.signs 8 0x925353929372536253973297729575407293724354925062603240314321427042102163724332614031432172302130))).map Grid.toRows)
private def box5188_6_gram27_run0 : Option (Grid 12) := box5188_6_gram27_run0Rows.map Grid.ofRows
private theorem box5188_6_gram27_run0_eq : (box5188_6_gram26_left.bind (run row5188Orientation.signs 8 0x925353929372536253973297729575407293724354925062603240314321427042102163724332614031432172302130)) = box5188_6_gram27_run0 := by decide +kernel

private def box5188_6_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram27_run0.bind (run row5188Orientation.signs 8 0x9253539293725362539732977295754072937243549250626032403143214270))).map Grid.toRows)
private def box5188_6_gram27_run8 : Option (Grid 12) := box5188_6_gram27_run8Rows.map Grid.ofRows
private theorem box5188_6_gram27_run8_eq : (box5188_6_gram27_run0.bind (run row5188Orientation.signs 8 0x9253539293725362539732977295754072937243549250626032403143214270)) = box5188_6_gram27_run8 := by decide +kernel

private def box5188_6_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram27_run8.bind (run row5188Orientation.signs 8 0x92535392937253625397329772957540))).map Grid.toRows)
private def box5188_6_gram27_run16 : Option (Grid 12) := box5188_6_gram27_run16Rows.map Grid.ofRows
private theorem box5188_6_gram27_run16_eq : (box5188_6_gram27_run8.bind (run row5188Orientation.signs 8 0x92535392937253625397329772957540)) = box5188_6_gram27_run16 := by decide +kernel

private theorem box5188_6_gram27_run : box5188_6_gram26_left.bind (run row5188Orientation.signs 24 0x925353929372536253973297729575407293724354925062603240314321427042102163724332614031432172302130) = box5188_6_gram27_run16 :=
  run_from_eq row5188Orientation.signs 8 16 0x925353929372536253973297729575407293724354925062603240314321427042102163724332614031432172302130 box5188_6_gram27_run0_eq (run_from_eq row5188Orientation.signs 8 8 0x9253539293725362539732977295754072937243549250626032403143214270 box5188_6_gram27_run8_eq (box5188_6_gram27_run16_eq))

def box5188_6_gram27 : Tree 12 := .close 24 0x925353929372536253973297729575407293724354925062603240314321427042102163724332614031432172302130
private theorem box5188_6_gram27_checked : box5188_6_gram27.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box5188_6_gram27_run (by decide +kernel)

private def box5188_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram26_right.bind (run row5188Orientation.signs 8 0x91529132513221305320539732977295507475437243549251925362914251426521432140214230512032105192506291326032403143212130421032102130))).map Grid.toRows)
private def box5188_6_gram28_run0 : Option (Grid 12) := box5188_6_gram28_run0Rows.map Grid.ofRows
private theorem box5188_6_gram28_run0_eq : (box5188_6_gram26_right.bind (run row5188Orientation.signs 8 0x91529132513221305320539732977295507475437243549251925362914251426521432140214230512032105192506291326032403143212130421032102130)) = box5188_6_gram28_run0 := by decide +kernel

private def box5188_6_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram28_run0.bind (run row5188Orientation.signs 8 0x915291325132213053205397329772955074754372435492519253629142514265214321402142305120321051925062))).map Grid.toRows)
private def box5188_6_gram28_run8 : Option (Grid 12) := box5188_6_gram28_run8Rows.map Grid.ofRows
private theorem box5188_6_gram28_run8_eq : (box5188_6_gram28_run0.bind (run row5188Orientation.signs 8 0x915291325132213053205397329772955074754372435492519253629142514265214321402142305120321051925062)) = box5188_6_gram28_run8 := by decide +kernel

private def box5188_6_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram28_run8.bind (run row5188Orientation.signs 8 0x9152913251322130532053973297729550747543724354925192536291425142))).map Grid.toRows)
private def box5188_6_gram28_run16 : Option (Grid 12) := box5188_6_gram28_run16Rows.map Grid.ofRows
private theorem box5188_6_gram28_run16_eq : (box5188_6_gram28_run8.bind (run row5188Orientation.signs 8 0x9152913251322130532053973297729550747543724354925192536291425142)) = box5188_6_gram28_run16 := by decide +kernel

private def box5188_6_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram28_run16.bind (run row5188Orientation.signs 8 0x91529132513221305320539732977295))).map Grid.toRows)
private def box5188_6_gram28_run24 : Option (Grid 12) := box5188_6_gram28_run24Rows.map Grid.ofRows
private theorem box5188_6_gram28_run24_eq : (box5188_6_gram28_run16.bind (run row5188Orientation.signs 8 0x91529132513221305320539732977295)) = box5188_6_gram28_run24 := by decide +kernel

private theorem box5188_6_gram28_run : box5188_6_gram26_right.bind (run row5188Orientation.signs 32 0x91529132513221305320539732977295507475437243549251925362914251426521432140214230512032105192506291326032403143212130421032102130) = box5188_6_gram28_run24 :=
  run_from_eq row5188Orientation.signs 8 24 0x91529132513221305320539732977295507475437243549251925362914251426521432140214230512032105192506291326032403143212130421032102130 box5188_6_gram28_run0_eq (run_from_eq row5188Orientation.signs 8 16 0x915291325132213053205397329772955074754372435492519253629142514265214321402142305120321051925062 box5188_6_gram28_run8_eq (run_from_eq row5188Orientation.signs 8 8 0x9152913251322130532053973297729550747543724354925192536291425142 box5188_6_gram28_run16_eq (box5188_6_gram28_run24_eq)))

def box5188_6_gram28 : Tree 12 := .close 32 0x91529132513221305320539732977295507475437243549251925362914251426521432140214230512032105192506291326032403143212130421032102130
private theorem box5188_6_gram28_checked : box5188_6_gram28.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box5188_6_gram28_run (by decide +kernel)

def box5188_6_gram26 : Tree 12 := .split 1 0x5397 2 3 (81195570124292) box5188_6_gram27 box5188_6_gram28
private theorem box5188_6_gram26_checked : box5188_6_gram26.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box5188_6_gram26_run box5188_6_gram26_left_eq box5188_6_gram26_right_eq box5188_6_gram27_checked box5188_6_gram28_checked

private def box5188_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram25_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_6_gram29_run0 : Option (Grid 12) := box5188_6_gram29_run0Rows.map Grid.ofRows
private theorem box5188_6_gram29_run0_eq : (box5188_6_gram25_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_6_gram29_run0 := by decide +kernel

private theorem box5188_6_gram29_run : box5188_6_gram25_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_6_gram29_run0 :=
  box5188_6_gram29_run0_eq

private def box5188_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram29_run0 0 0 2 3 (81195570124292) false).map Grid.toRows)
private def box5188_6_gram29_left : Option (Grid 12) := box5188_6_gram29_leftRows.map Grid.ofRows
private theorem box5188_6_gram29_left_eq : splitChild? row5188Orientation.signs box5188_6_gram29_run0 0 0 2 3 (81195570124292) false = box5188_6_gram29_left := by decide +kernel

private def box5188_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_6_gram29_run0 0 0 2 3 (81195570124292) true).map Grid.toRows)
private def box5188_6_gram29_right : Option (Grid 12) := box5188_6_gram29_rightRows.map Grid.ofRows
private theorem box5188_6_gram29_right_eq : splitChild? row5188Orientation.signs box5188_6_gram29_run0 0 0 2 3 (81195570124292) true = box5188_6_gram29_right := by decide +kernel

private def box5188_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram29_left.bind (run row5188Orientation.signs 8 0x21732143437271424321213072957594549342937243549253925362326165214321512051944293216350629132613243212130))).map Grid.toRows)
private def box5188_6_gram30_run0 : Option (Grid 12) := box5188_6_gram30_run0Rows.map Grid.ofRows
private theorem box5188_6_gram30_run0_eq : (box5188_6_gram29_left.bind (run row5188Orientation.signs 8 0x21732143437271424321213072957594549342937243549253925362326165214321512051944293216350629132613243212130)) = box5188_6_gram30_run0 := by decide +kernel

private def box5188_6_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram30_run0.bind (run row5188Orientation.signs 8 0x217321434372714243212130729575945493429372435492539253623261652143215120))).map Grid.toRows)
private def box5188_6_gram30_run8 : Option (Grid 12) := box5188_6_gram30_run8Rows.map Grid.ofRows
private theorem box5188_6_gram30_run8_eq : (box5188_6_gram30_run0.bind (run row5188Orientation.signs 8 0x217321434372714243212130729575945493429372435492539253623261652143215120)) = box5188_6_gram30_run8 := by decide +kernel

private def box5188_6_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram30_run8.bind (run row5188Orientation.signs 8 0x2173214343727142432121307295759454934293))).map Grid.toRows)
private def box5188_6_gram30_run16 : Option (Grid 12) := box5188_6_gram30_run16Rows.map Grid.ofRows
private theorem box5188_6_gram30_run16_eq : (box5188_6_gram30_run8.bind (run row5188Orientation.signs 8 0x2173214343727142432121307295759454934293)) = box5188_6_gram30_run16 := by decide +kernel

private def box5188_6_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram30_run16.bind (run row5188Orientation.signs 2 0x21732143))).map Grid.toRows)
private def box5188_6_gram30_run24 : Option (Grid 12) := box5188_6_gram30_run24Rows.map Grid.ofRows
private theorem box5188_6_gram30_run24_eq : (box5188_6_gram30_run16.bind (run row5188Orientation.signs 2 0x21732143)) = box5188_6_gram30_run24 := by decide +kernel

private theorem box5188_6_gram30_run : box5188_6_gram29_left.bind (run row5188Orientation.signs 26 0x21732143437271424321213072957594549342937243549253925362326165214321512051944293216350629132613243212130) = box5188_6_gram30_run24 :=
  run_from_eq row5188Orientation.signs 8 18 0x21732143437271424321213072957594549342937243549253925362326165214321512051944293216350629132613243212130 box5188_6_gram30_run0_eq (run_from_eq row5188Orientation.signs 8 10 0x217321434372714243212130729575945493429372435492539253623261652143215120 box5188_6_gram30_run8_eq (run_from_eq row5188Orientation.signs 8 2 0x2173214343727142432121307295759454934293 box5188_6_gram30_run16_eq (box5188_6_gram30_run24_eq)))

def box5188_6_gram30 : Tree 12 := .close 26 0x21732143437271424321213072957594549342937243549253925362326165214321512051944293216350629132613243212130
private theorem box5188_6_gram30_checked : box5188_6_gram30.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box5188_6_gram30_run (by decide +kernel)

private def box5188_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram29_right.bind (run row5188Orientation.signs 8 0x71427132324142302130321043b9b4957295b36553745493754372435492539275216521432142302130512032105194724353625062913260324031652143212130512042103210519450629132403143212130))).map Grid.toRows)
private def box5188_6_gram31_run0 : Option (Grid 12) := box5188_6_gram31_run0Rows.map Grid.ofRows
private theorem box5188_6_gram31_run0_eq : (box5188_6_gram29_right.bind (run row5188Orientation.signs 8 0x71427132324142302130321043b9b4957295b36553745493754372435492539275216521432142302130512032105194724353625062913260324031652143212130512042103210519450629132403143212130)) = box5188_6_gram31_run0 := by decide +kernel

private def box5188_6_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram31_run0.bind (run row5188Orientation.signs 8 0x71427132324142302130321043b9b4957295b365537454937543724354925392752165214321423021305120321051947243536250629132603240316521432121305120))).map Grid.toRows)
private def box5188_6_gram31_run8 : Option (Grid 12) := box5188_6_gram31_run8Rows.map Grid.ofRows
private theorem box5188_6_gram31_run8_eq : (box5188_6_gram31_run0.bind (run row5188Orientation.signs 8 0x71427132324142302130321043b9b4957295b365537454937543724354925392752165214321423021305120321051947243536250629132603240316521432121305120)) = box5188_6_gram31_run8 := by decide +kernel

private def box5188_6_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram31_run8.bind (run row5188Orientation.signs 8 0x71427132324142302130321043b9b4957295b3655374549375437243549253927521652143214230213051203210519472435362))).map Grid.toRows)
private def box5188_6_gram31_run16 : Option (Grid 12) := box5188_6_gram31_run16Rows.map Grid.ofRows
private theorem box5188_6_gram31_run16_eq : (box5188_6_gram31_run8.bind (run row5188Orientation.signs 8 0x71427132324142302130321043b9b4957295b3655374549375437243549253927521652143214230213051203210519472435362)) = box5188_6_gram31_run16 := by decide +kernel

private def box5188_6_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram31_run16.bind (run row5188Orientation.signs 8 0x71427132324142302130321043b9b4957295b36553745493754372435492539275216521))).map Grid.toRows)
private def box5188_6_gram31_run24 : Option (Grid 12) := box5188_6_gram31_run24Rows.map Grid.ofRows
private theorem box5188_6_gram31_run24_eq : (box5188_6_gram31_run16.bind (run row5188Orientation.signs 8 0x71427132324142302130321043b9b4957295b36553745493754372435492539275216521)) = box5188_6_gram31_run24 := by decide +kernel

private def box5188_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram31_run24.bind (run row5188Orientation.signs 8 0x71427132324142302130321043b9b4957295b365))).map Grid.toRows)
private def box5188_6_gram31_run32 : Option (Grid 12) := box5188_6_gram31_run32Rows.map Grid.ofRows
private theorem box5188_6_gram31_run32_eq : (box5188_6_gram31_run24.bind (run row5188Orientation.signs 8 0x71427132324142302130321043b9b4957295b365)) = box5188_6_gram31_run32 := by decide +kernel

private def box5188_6_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_6_gram31_run32.bind (run row5188Orientation.signs 2 0x71427132))).map Grid.toRows)
private def box5188_6_gram31_run40 : Option (Grid 12) := box5188_6_gram31_run40Rows.map Grid.ofRows
private theorem box5188_6_gram31_run40_eq : (box5188_6_gram31_run32.bind (run row5188Orientation.signs 2 0x71427132)) = box5188_6_gram31_run40 := by decide +kernel

private theorem box5188_6_gram31_run : box5188_6_gram29_right.bind (run row5188Orientation.signs 42 0x71427132324142302130321043b9b4957295b36553745493754372435492539275216521432142302130512032105194724353625062913260324031652143212130512042103210519450629132403143212130) = box5188_6_gram31_run40 :=
  run_from_eq row5188Orientation.signs 8 34 0x71427132324142302130321043b9b4957295b36553745493754372435492539275216521432142302130512032105194724353625062913260324031652143212130512042103210519450629132403143212130 box5188_6_gram31_run0_eq (run_from_eq row5188Orientation.signs 8 26 0x71427132324142302130321043b9b4957295b365537454937543724354925392752165214321423021305120321051947243536250629132603240316521432121305120 box5188_6_gram31_run8_eq (run_from_eq row5188Orientation.signs 8 18 0x71427132324142302130321043b9b4957295b3655374549375437243549253927521652143214230213051203210519472435362 box5188_6_gram31_run16_eq (run_from_eq row5188Orientation.signs 8 10 0x71427132324142302130321043b9b4957295b36553745493754372435492539275216521 box5188_6_gram31_run24_eq (run_from_eq row5188Orientation.signs 8 2 0x71427132324142302130321043b9b4957295b365 box5188_6_gram31_run32_eq (box5188_6_gram31_run40_eq)))))

def box5188_6_gram31 : Tree 12 := .close 42 0x71427132324142302130321043b9b4957295b36553745493754372435492539275216521432142302130512032105194724353625062913260324031652143212130512042103210519450629132403143212130
private theorem box5188_6_gram31_checked : box5188_6_gram31.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box5188_6_gram31_run (by decide +kernel)

def box5188_6_gram29 : Tree 12 := .split 1 0x5397 2 3 (81195570124292) box5188_6_gram30 box5188_6_gram31
private theorem box5188_6_gram29_checked : box5188_6_gram29.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box5188_6_gram29_run box5188_6_gram29_left_eq box5188_6_gram29_right_eq box5188_6_gram30_checked box5188_6_gram31_checked

def box5188_6_gram25 : Tree 12 := .split 9 0x421040314321421040314321421072954295 3 9 (-65088455757823) box5188_6_gram26 box5188_6_gram29
private theorem box5188_6_gram25_checked : box5188_6_gram25.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box5188_6_gram25_run box5188_6_gram25_left_eq box5188_6_gram25_right_eq box5188_6_gram26_checked box5188_6_gram29_checked

def box5188_6_gram13 : Tree 12 := .split 0 0x0 2 9 (66641564686244) box5188_6_gram14 box5188_6_gram25
theorem box5188_6_gram13_checked : box5188_6_gram13.checkToFrom row5188Orientation.signs (fun _ => false) box5188_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box5188_6_gram13_run box5188_6_gram13_left_eq box5188_6_gram13_right_eq box5188_6_gram14_checked box5188_6_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

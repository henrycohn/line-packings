module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box11.Bounds

/-! # Gram checks for row 5188 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_11_gram15_run : box5188_11_gram1_right.bind (run row5188Orientation.signs 0 0x0) = box5188_11_gram1_right :=
  run_from_zero row5188Orientation.signs 0 box5188_11_gram1_right

private def box5188_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram1_right 0 0 2 9 (70274246969371) false).map Grid.toRows)
private def box5188_11_gram15_left : Option (Grid 12) := box5188_11_gram15_leftRows.map Grid.ofRows
private theorem box5188_11_gram15_left_eq : splitChild? row5188Orientation.signs box5188_11_gram1_right 0 0 2 9 (70274246969371) false = box5188_11_gram15_left := by decide +kernel

private def box5188_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram1_right 0 0 2 9 (70274246969371) true).map Grid.toRows)
private def box5188_11_gram15_right : Option (Grid 12) := box5188_11_gram15_rightRows.map Grid.ofRows
private theorem box5188_11_gram15_right_eq : splitChild? row5188Orientation.signs box5188_11_gram1_right 0 0 2 9 (70274246969371) true = box5188_11_gram15_right := by decide +kernel

private theorem box5188_11_gram16_run : box5188_11_gram15_left.bind (run row5188Orientation.signs 0 0x0) = box5188_11_gram15_left :=
  run_from_zero row5188Orientation.signs 0 box5188_11_gram15_left

private def box5188_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram15_left 0 0 3 9 (-67873887577761) false).map Grid.toRows)
private def box5188_11_gram16_left : Option (Grid 12) := box5188_11_gram16_leftRows.map Grid.ofRows
private theorem box5188_11_gram16_left_eq : splitChild? row5188Orientation.signs box5188_11_gram15_left 0 0 3 9 (-67873887577761) false = box5188_11_gram16_left := by decide +kernel

private def box5188_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram15_left 0 0 3 9 (-67873887577761) true).map Grid.toRows)
private def box5188_11_gram16_right : Option (Grid 12) := box5188_11_gram16_rightRows.map Grid.ofRows
private theorem box5188_11_gram16_right_eq : splitChild? row5188Orientation.signs box5188_11_gram15_left 0 0 3 9 (-67873887577761) true = box5188_11_gram16_right := by decide +kernel

private def box5188_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram16_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_11_gram17_run0 : Option (Grid 12) := box5188_11_gram17_run0Rows.map Grid.ofRows
private theorem box5188_11_gram17_run0_eq : (box5188_11_gram16_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_11_gram17_run0 := by decide +kernel

private theorem box5188_11_gram17_run : box5188_11_gram16_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_11_gram17_run0 :=
  box5188_11_gram17_run0_eq

private def box5188_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram17_run0 0 0 2 3 (85062988375065) false).map Grid.toRows)
private def box5188_11_gram17_left : Option (Grid 12) := box5188_11_gram17_leftRows.map Grid.ofRows
private theorem box5188_11_gram17_left_eq : splitChild? row5188Orientation.signs box5188_11_gram17_run0 0 0 2 3 (85062988375065) false = box5188_11_gram17_left := by decide +kernel

private def box5188_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram17_run0 0 0 2 3 (85062988375065) true).map Grid.toRows)
private def box5188_11_gram17_right : Option (Grid 12) := box5188_11_gram17_rightRows.map Grid.ofRows
private theorem box5188_11_gram17_right_eq : splitChild? row5188Orientation.signs box5188_11_gram17_run0 0 0 2 3 (85062988375065) true = box5188_11_gram17_right := by decide +kernel

private def box5188_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram17_left.bind (run row5188Orientation.signs 8 0x21305120536250626032326165216130213051205062603232616521613021305120519250629132603232616130213060323261613021636032326172302130))).map Grid.toRows)
private def box5188_11_gram18_run0 : Option (Grid 12) := box5188_11_gram18_run0Rows.map Grid.ofRows
private theorem box5188_11_gram18_run0_eq : (box5188_11_gram17_left.bind (run row5188Orientation.signs 8 0x21305120536250626032326165216130213051205062603232616521613021305120519250629132603232616130213060323261613021636032326172302130)) = box5188_11_gram18_run0 := by decide +kernel

private def box5188_11_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram18_run0.bind (run row5188Orientation.signs 8 0x213051205362506260323261652161302130512050626032326165216130213051205192506291326032326161302130))).map Grid.toRows)
private def box5188_11_gram18_run8 : Option (Grid 12) := box5188_11_gram18_run8Rows.map Grid.ofRows
private theorem box5188_11_gram18_run8_eq : (box5188_11_gram18_run0.bind (run row5188Orientation.signs 8 0x213051205362506260323261652161302130512050626032326165216130213051205192506291326032326161302130)) = box5188_11_gram18_run8 := by decide +kernel

private def box5188_11_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram18_run8.bind (run row5188Orientation.signs 8 0x2130512053625062603232616521613021305120506260323261652161302130))).map Grid.toRows)
private def box5188_11_gram18_run16 : Option (Grid 12) := box5188_11_gram18_run16Rows.map Grid.ofRows
private theorem box5188_11_gram18_run16_eq : (box5188_11_gram18_run8.bind (run row5188Orientation.signs 8 0x2130512053625062603232616521613021305120506260323261652161302130)) = box5188_11_gram18_run16 := by decide +kernel

private def box5188_11_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram18_run16.bind (run row5188Orientation.signs 8 0x21305120536250626032326165216130))).map Grid.toRows)
private def box5188_11_gram18_run24 : Option (Grid 12) := box5188_11_gram18_run24Rows.map Grid.ofRows
private theorem box5188_11_gram18_run24_eq : (box5188_11_gram18_run16.bind (run row5188Orientation.signs 8 0x21305120536250626032326165216130)) = box5188_11_gram18_run24 := by decide +kernel

private theorem box5188_11_gram18_run : box5188_11_gram17_left.bind (run row5188Orientation.signs 32 0x21305120536250626032326165216130213051205062603232616521613021305120519250629132603232616130213060323261613021636032326172302130) = box5188_11_gram18_run24 :=
  run_from_eq row5188Orientation.signs 8 24 0x21305120536250626032326165216130213051205062603232616521613021305120519250629132603232616130213060323261613021636032326172302130 box5188_11_gram18_run0_eq (run_from_eq row5188Orientation.signs 8 16 0x213051205362506260323261652161302130512050626032326165216130213051205192506291326032326161302130 box5188_11_gram18_run8_eq (run_from_eq row5188Orientation.signs 8 8 0x2130512053625062603232616521613021305120506260323261652161302130 box5188_11_gram18_run16_eq (box5188_11_gram18_run24_eq)))

private def box5188_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram18_run24 0 0 2 9 (47885108687234) false).map Grid.toRows)
private def box5188_11_gram18_left : Option (Grid 12) := box5188_11_gram18_leftRows.map Grid.ofRows
private theorem box5188_11_gram18_left_eq : splitChild? row5188Orientation.signs box5188_11_gram18_run24 0 0 2 9 (47885108687234) false = box5188_11_gram18_left := by decide +kernel

private def box5188_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram18_run24 0 0 2 9 (47885108687234) true).map Grid.toRows)
private def box5188_11_gram18_right : Option (Grid 12) := box5188_11_gram18_rightRows.map Grid.ofRows
private theorem box5188_11_gram18_right_eq : splitChild? row5188Orientation.signs box5188_11_gram18_run24 0 0 2 9 (47885108687234) true = box5188_11_gram18_right := by decide +kernel

private def box5188_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram18_left.bind (run row5188Orientation.signs 8 0x3162615261325132326153972163615251327521512053975062752165217295729351929132))).map Grid.toRows)
private def box5188_11_gram19_run0 : Option (Grid 12) := box5188_11_gram19_run0Rows.map Grid.ofRows
private theorem box5188_11_gram19_run0_eq : (box5188_11_gram18_left.bind (run row5188Orientation.signs 8 0x3162615261325132326153972163615251327521512053975062752165217295729351929132)) = box5188_11_gram19_run0 := by decide +kernel

private def box5188_11_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram19_run0.bind (run row5188Orientation.signs 8 0x31626152613251323261539721636152513275215120))).map Grid.toRows)
private def box5188_11_gram19_run8 : Option (Grid 12) := box5188_11_gram19_run8Rows.map Grid.ofRows
private theorem box5188_11_gram19_run8_eq : (box5188_11_gram19_run0.bind (run row5188Orientation.signs 8 0x31626152613251323261539721636152513275215120)) = box5188_11_gram19_run8 := by decide +kernel

private def box5188_11_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram19_run8.bind (run row5188Orientation.signs 3 0x316261526132))).map Grid.toRows)
private def box5188_11_gram19_run16 : Option (Grid 12) := box5188_11_gram19_run16Rows.map Grid.ofRows
private theorem box5188_11_gram19_run16_eq : (box5188_11_gram19_run8.bind (run row5188Orientation.signs 3 0x316261526132)) = box5188_11_gram19_run16 := by decide +kernel

private theorem box5188_11_gram19_run : box5188_11_gram18_left.bind (run row5188Orientation.signs 19 0x3162615261325132326153972163615251327521512053975062752165217295729351929132) = box5188_11_gram19_run16 :=
  run_from_eq row5188Orientation.signs 8 11 0x3162615261325132326153972163615251327521512053975062752165217295729351929132 box5188_11_gram19_run0_eq (run_from_eq row5188Orientation.signs 8 3 0x31626152613251323261539721636152513275215120 box5188_11_gram19_run8_eq (box5188_11_gram19_run16_eq))

def box5188_11_gram19 : Tree 12 := .close 19 0x3162615261325132326153972163615251327521512053975062752165217295729351929132
private theorem box5188_11_gram19_checked : box5188_11_gram19.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box5188_11_gram19_run (by decide +kernel)

private def box5188_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram18_right.bind (run row5188Orientation.signs 8 0x1053519253625062513260325032652150212130539732977295756372635132762153977295752165217693519271325132962172955163539251929132))).map Grid.toRows)
private def box5188_11_gram20_run0 : Option (Grid 12) := box5188_11_gram20_run0Rows.map Grid.ofRows
private theorem box5188_11_gram20_run0_eq : (box5188_11_gram18_right.bind (run row5188Orientation.signs 8 0x1053519253625062513260325032652150212130539732977295756372635132762153977295752165217693519271325132962172955163539251929132)) = box5188_11_gram20_run0 := by decide +kernel

private def box5188_11_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram20_run0.bind (run row5188Orientation.signs 8 0x10535192536250625132603250326521502121305397329772957563726351327621539772957521652176935192))).map Grid.toRows)
private def box5188_11_gram20_run8 : Option (Grid 12) := box5188_11_gram20_run8Rows.map Grid.ofRows
private theorem box5188_11_gram20_run8_eq : (box5188_11_gram20_run0.bind (run row5188Orientation.signs 8 0x10535192536250625132603250326521502121305397329772957563726351327621539772957521652176935192)) = box5188_11_gram20_run8 := by decide +kernel

private def box5188_11_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram20_run8.bind (run row5188Orientation.signs 8 0x105351925362506251326032503265215021213053973297729575637263))).map Grid.toRows)
private def box5188_11_gram20_run16 : Option (Grid 12) := box5188_11_gram20_run16Rows.map Grid.ofRows
private theorem box5188_11_gram20_run16_eq : (box5188_11_gram20_run8.bind (run row5188Orientation.signs 8 0x105351925362506251326032503265215021213053973297729575637263)) = box5188_11_gram20_run16 := by decide +kernel

private def box5188_11_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram20_run16.bind (run row5188Orientation.signs 7 0x1053519253625062513260325032))).map Grid.toRows)
private def box5188_11_gram20_run24 : Option (Grid 12) := box5188_11_gram20_run24Rows.map Grid.ofRows
private theorem box5188_11_gram20_run24_eq : (box5188_11_gram20_run16.bind (run row5188Orientation.signs 7 0x1053519253625062513260325032)) = box5188_11_gram20_run24 := by decide +kernel

private theorem box5188_11_gram20_run : box5188_11_gram18_right.bind (run row5188Orientation.signs 31 0x1053519253625062513260325032652150212130539732977295756372635132762153977295752165217693519271325132962172955163539251929132) = box5188_11_gram20_run24 :=
  run_from_eq row5188Orientation.signs 8 23 0x1053519253625062513260325032652150212130539732977295756372635132762153977295752165217693519271325132962172955163539251929132 box5188_11_gram20_run0_eq (run_from_eq row5188Orientation.signs 8 15 0x10535192536250625132603250326521502121305397329772957563726351327621539772957521652176935192 box5188_11_gram20_run8_eq (run_from_eq row5188Orientation.signs 8 7 0x105351925362506251326032503265215021213053973297729575637263 box5188_11_gram20_run16_eq (box5188_11_gram20_run24_eq)))

def box5188_11_gram20 : Tree 12 := .close 31 0x1053519253625062513260325032652150212130539732977295756372635132762153977295752165217693519271325132962172955163539251929132
private theorem box5188_11_gram20_checked : box5188_11_gram20.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram20_run (by decide +kernel)

def box5188_11_gram18 : Tree 12 := .split 32 0x21305120536250626032326165216130213051205062603232616521613021305120519250629132603232616130213060323261613021636032326172302130 2 9 (47885108687234) box5188_11_gram19 box5188_11_gram20
private theorem box5188_11_gram18_checked : box5188_11_gram18.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram18_run box5188_11_gram18_left_eq box5188_11_gram18_right_eq box5188_11_gram19_checked box5188_11_gram20_checked

private def box5188_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram17_right.bind (run row5188Orientation.signs 8 0x4321423051203210b2655362506261326032403165214321423021305120421032104031432121304210321042935192506260322130))).map Grid.toRows)
private def box5188_11_gram21_run0 : Option (Grid 12) := box5188_11_gram21_run0Rows.map Grid.ofRows
private theorem box5188_11_gram21_run0_eq : (box5188_11_gram17_right.bind (run row5188Orientation.signs 8 0x4321423051203210b2655362506261326032403165214321423021305120421032104031432121304210321042935192506260322130)) = box5188_11_gram21_run0 := by decide +kernel

private def box5188_11_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram21_run0.bind (run row5188Orientation.signs 8 0x4321423051203210b26553625062613260324031652143214230213051204210321040314321))).map Grid.toRows)
private def box5188_11_gram21_run8 : Option (Grid 12) := box5188_11_gram21_run8Rows.map Grid.ofRows
private theorem box5188_11_gram21_run8_eq : (box5188_11_gram21_run0.bind (run row5188Orientation.signs 8 0x4321423051203210b26553625062613260324031652143214230213051204210321040314321)) = box5188_11_gram21_run8 := by decide +kernel

private def box5188_11_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram21_run8.bind (run row5188Orientation.signs 8 0x4321423051203210b265536250626132603240316521))).map Grid.toRows)
private def box5188_11_gram21_run16 : Option (Grid 12) := box5188_11_gram21_run16Rows.map Grid.ofRows
private theorem box5188_11_gram21_run16_eq : (box5188_11_gram21_run8.bind (run row5188Orientation.signs 8 0x4321423051203210b265536250626132603240316521)) = box5188_11_gram21_run16 := by decide +kernel

private def box5188_11_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram21_run16.bind (run row5188Orientation.signs 3 0x432142305120))).map Grid.toRows)
private def box5188_11_gram21_run24 : Option (Grid 12) := box5188_11_gram21_run24Rows.map Grid.ofRows
private theorem box5188_11_gram21_run24_eq : (box5188_11_gram21_run16.bind (run row5188Orientation.signs 3 0x432142305120)) = box5188_11_gram21_run24 := by decide +kernel

private theorem box5188_11_gram21_run : box5188_11_gram17_right.bind (run row5188Orientation.signs 27 0x4321423051203210b2655362506261326032403165214321423021305120421032104031432121304210321042935192506260322130) = box5188_11_gram21_run24 :=
  run_from_eq row5188Orientation.signs 8 19 0x4321423051203210b2655362506261326032403165214321423021305120421032104031432121304210321042935192506260322130 box5188_11_gram21_run0_eq (run_from_eq row5188Orientation.signs 8 11 0x4321423051203210b26553625062613260324031652143214230213051204210321040314321 box5188_11_gram21_run8_eq (run_from_eq row5188Orientation.signs 8 3 0x4321423051203210b265536250626132603240316521 box5188_11_gram21_run16_eq (box5188_11_gram21_run24_eq)))

private def box5188_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram21_run24 0 0 2 9 (47885108687234) false).map Grid.toRows)
private def box5188_11_gram21_left : Option (Grid 12) := box5188_11_gram21_leftRows.map Grid.ofRows
private theorem box5188_11_gram21_left_eq : splitChild? row5188Orientation.signs box5188_11_gram21_run24 0 0 2 9 (47885108687234) false = box5188_11_gram21_left := by decide +kernel

private def box5188_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram21_run24 0 0 2 9 (47885108687234) true).map Grid.toRows)
private def box5188_11_gram21_right : Option (Grid 12) := box5188_11_gram21_rightRows.map Grid.ofRows
private theorem box5188_11_gram21_right_eq : splitChild? row5188Orientation.signs box5188_11_gram21_run24 0 0 2 9 (47885108687234) true = box5188_11_gram21_right := by decide +kernel

private def box5188_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram21_left.bind (run row5188Orientation.signs 8 0xb19491b2b192b291b261b165b1526521b19451929132))).map Grid.toRows)
private def box5188_11_gram22_run0 : Option (Grid 12) := box5188_11_gram22_run0Rows.map Grid.ofRows
private theorem box5188_11_gram22_run0_eq : (box5188_11_gram21_left.bind (run row5188Orientation.signs 8 0xb19491b2b192b291b261b165b1526521b19451929132)) = box5188_11_gram22_run0 := by decide +kernel

private def box5188_11_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram22_run0.bind (run row5188Orientation.signs 3 0xb19491b2b192))).map Grid.toRows)
private def box5188_11_gram22_run8 : Option (Grid 12) := box5188_11_gram22_run8Rows.map Grid.ofRows
private theorem box5188_11_gram22_run8_eq : (box5188_11_gram22_run0.bind (run row5188Orientation.signs 3 0xb19491b2b192)) = box5188_11_gram22_run8 := by decide +kernel

private theorem box5188_11_gram22_run : box5188_11_gram21_left.bind (run row5188Orientation.signs 11 0xb19491b2b192b291b261b165b1526521b19451929132) = box5188_11_gram22_run8 :=
  run_from_eq row5188Orientation.signs 8 3 0xb19491b2b192b291b261b165b1526521b19451929132 box5188_11_gram22_run0_eq (box5188_11_gram22_run8_eq)

def box5188_11_gram22 : Tree 12 := .close 11 0xb19491b2b192b291b261b165b1526521b19451929132
private theorem box5188_11_gram22_checked : box5188_11_gram22.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box5188_11_gram22_run (by decide +kernel)

private def box5188_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram21_right.bind (run row5188Orientation.signs 8 0xb165b194b453915265325132539732977295b3657293754372435492652143217540423042935492539251929132403143214230))).map Grid.toRows)
private def box5188_11_gram23_run0 : Option (Grid 12) := box5188_11_gram23_run0Rows.map Grid.ofRows
private theorem box5188_11_gram23_run0_eq : (box5188_11_gram21_right.bind (run row5188Orientation.signs 8 0xb165b194b453915265325132539732977295b3657293754372435492652143217540423042935492539251929132403143214230)) = box5188_11_gram23_run0 := by decide +kernel

private def box5188_11_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram23_run0.bind (run row5188Orientation.signs 8 0xb165b194b453915265325132539732977295b36572937543724354926521432175404230))).map Grid.toRows)
private def box5188_11_gram23_run8 : Option (Grid 12) := box5188_11_gram23_run8Rows.map Grid.ofRows
private theorem box5188_11_gram23_run8_eq : (box5188_11_gram23_run0.bind (run row5188Orientation.signs 8 0xb165b194b453915265325132539732977295b36572937543724354926521432175404230)) = box5188_11_gram23_run8 := by decide +kernel

private def box5188_11_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram23_run8.bind (run row5188Orientation.signs 8 0xb165b194b453915265325132539732977295b365))).map Grid.toRows)
private def box5188_11_gram23_run16 : Option (Grid 12) := box5188_11_gram23_run16Rows.map Grid.ofRows
private theorem box5188_11_gram23_run16_eq : (box5188_11_gram23_run8.bind (run row5188Orientation.signs 8 0xb165b194b453915265325132539732977295b365)) = box5188_11_gram23_run16 := by decide +kernel

private def box5188_11_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram23_run16.bind (run row5188Orientation.signs 2 0xb165b194))).map Grid.toRows)
private def box5188_11_gram23_run24 : Option (Grid 12) := box5188_11_gram23_run24Rows.map Grid.ofRows
private theorem box5188_11_gram23_run24_eq : (box5188_11_gram23_run16.bind (run row5188Orientation.signs 2 0xb165b194)) = box5188_11_gram23_run24 := by decide +kernel

private theorem box5188_11_gram23_run : box5188_11_gram21_right.bind (run row5188Orientation.signs 26 0xb165b194b453915265325132539732977295b3657293754372435492652143217540423042935492539251929132403143214230) = box5188_11_gram23_run24 :=
  run_from_eq row5188Orientation.signs 8 18 0xb165b194b453915265325132539732977295b3657293754372435492652143217540423042935492539251929132403143214230 box5188_11_gram23_run0_eq (run_from_eq row5188Orientation.signs 8 10 0xb165b194b453915265325132539732977295b36572937543724354926521432175404230 box5188_11_gram23_run8_eq (run_from_eq row5188Orientation.signs 8 2 0xb165b194b453915265325132539732977295b365 box5188_11_gram23_run16_eq (box5188_11_gram23_run24_eq)))

def box5188_11_gram23 : Tree 12 := .close 26 0xb165b194b453915265325132539732977295b3657293754372435492652143217540423042935492539251929132403143214230
private theorem box5188_11_gram23_checked : box5188_11_gram23.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram23_run (by decide +kernel)

def box5188_11_gram21 : Tree 12 := .split 27 0x4321423051203210b2655362506261326032403165214321423021305120421032104031432121304210321042935192506260322130 2 9 (47885108687234) box5188_11_gram22 box5188_11_gram23
private theorem box5188_11_gram21_checked : box5188_11_gram21.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box5188_11_gram21_run box5188_11_gram21_left_eq box5188_11_gram21_right_eq box5188_11_gram22_checked box5188_11_gram23_checked

def box5188_11_gram17 : Tree 12 := .split 1 0x5397 2 3 (85062988375065) box5188_11_gram18 box5188_11_gram21
private theorem box5188_11_gram17_checked : box5188_11_gram17.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram17_run box5188_11_gram17_left_eq box5188_11_gram17_right_eq box5188_11_gram18_checked box5188_11_gram21_checked

private def box5188_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram16_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_11_gram24_run0 : Option (Grid 12) := box5188_11_gram24_run0Rows.map Grid.ofRows
private theorem box5188_11_gram24_run0_eq : (box5188_11_gram16_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_11_gram24_run0 := by decide +kernel

private theorem box5188_11_gram24_run : box5188_11_gram16_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_11_gram24_run0 :=
  box5188_11_gram24_run0_eq

private def box5188_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram24_run0 0 0 2 3 (85062988375065) false).map Grid.toRows)
private def box5188_11_gram24_left : Option (Grid 12) := box5188_11_gram24_leftRows.map Grid.ofRows
private theorem box5188_11_gram24_left_eq : splitChild? row5188Orientation.signs box5188_11_gram24_run0 0 0 2 3 (85062988375065) false = box5188_11_gram24_left := by decide +kernel

private def box5188_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram24_run0 0 0 2 3 (85062988375065) true).map Grid.toRows)
private def box5188_11_gram24_right : Option (Grid 12) := box5188_11_gram24_rightRows.map Grid.ofRows
private theorem box5188_11_gram24_right_eq : splitChild? row5188Orientation.signs box5188_11_gram24_run0 0 0 2 3 (85062988375065) true = box5188_11_gram24_right := by decide +kernel

private def box5188_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram24_left.bind (run row5188Orientation.signs 8 0x2130506260323261652161302130512060323261216390635192506296329132613260322130))).map Grid.toRows)
private def box5188_11_gram25_run0 : Option (Grid 12) := box5188_11_gram25_run0Rows.map Grid.ofRows
private theorem box5188_11_gram25_run0_eq : (box5188_11_gram24_left.bind (run row5188Orientation.signs 8 0x2130506260323261652161302130512060323261216390635192506296329132613260322130)) = box5188_11_gram25_run0 := by decide +kernel

private def box5188_11_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram25_run0.bind (run row5188Orientation.signs 8 0x21305062603232616521613021305120603232612163))).map Grid.toRows)
private def box5188_11_gram25_run8 : Option (Grid 12) := box5188_11_gram25_run8Rows.map Grid.ofRows
private theorem box5188_11_gram25_run8_eq : (box5188_11_gram25_run0.bind (run row5188Orientation.signs 8 0x21305062603232616521613021305120603232612163)) = box5188_11_gram25_run8 := by decide +kernel

private def box5188_11_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram25_run8.bind (run row5188Orientation.signs 3 0x213050626032))).map Grid.toRows)
private def box5188_11_gram25_run16 : Option (Grid 12) := box5188_11_gram25_run16Rows.map Grid.ofRows
private theorem box5188_11_gram25_run16_eq : (box5188_11_gram25_run8.bind (run row5188Orientation.signs 3 0x213050626032)) = box5188_11_gram25_run16 := by decide +kernel

private theorem box5188_11_gram25_run : box5188_11_gram24_left.bind (run row5188Orientation.signs 19 0x2130506260323261652161302130512060323261216390635192506296329132613260322130) = box5188_11_gram25_run16 :=
  run_from_eq row5188Orientation.signs 8 11 0x2130506260323261652161302130512060323261216390635192506296329132613260322130 box5188_11_gram25_run0_eq (run_from_eq row5188Orientation.signs 8 3 0x21305062603232616521613021305120603232612163 box5188_11_gram25_run8_eq (box5188_11_gram25_run16_eq))

private def box5188_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram25_run16 0 0 2 9 (47885108687234) false).map Grid.toRows)
private def box5188_11_gram25_left : Option (Grid 12) := box5188_11_gram25_leftRows.map Grid.ofRows
private theorem box5188_11_gram25_left_eq : splitChild? row5188Orientation.signs box5188_11_gram25_run16 0 0 2 9 (47885108687234) false = box5188_11_gram25_left := by decide +kernel

private def box5188_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram25_run16 0 0 2 9 (47885108687234) true).map Grid.toRows)
private def box5188_11_gram25_right : Option (Grid 12) := box5188_11_gram25_rightRows.map Grid.ofRows
private theorem box5188_11_gram25_right_eq : splitChild? row5188Orientation.signs box5188_11_gram25_run16 0 0 2 9 (47885108687234) true = box5188_11_gram25_right := by decide +kernel

private def box5188_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram25_left.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365b265b793b2935163965353625062409165219620b396b195b36553925192509253629652905296329132903265215120))).map Grid.toRows)
private def box5188_11_gram26_run0 : Option (Grid 12) := box5188_11_gram26_run0Rows.map Grid.ofRows
private theorem box5188_11_gram26_run0_eq : (box5188_11_gram25_left.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365b265b793b2935163965353625062409165219620b396b195b36553925192509253629652905296329132903265215120)) = box5188_11_gram26_run0 := by decide +kernel

private def box5188_11_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram26_run0.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365b265b793b2935163965353625062409165219620b396b195b365539251925092))).map Grid.toRows)
private def box5188_11_gram26_run8 : Option (Grid 12) := box5188_11_gram26_run8Rows.map Grid.ofRows
private theorem box5188_11_gram26_run8_eq : (box5188_11_gram26_run0.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365b265b793b2935163965353625062409165219620b396b195b365539251925092)) = box5188_11_gram26_run8 := by decide +kernel

private def box5188_11_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram26_run8.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365b265b793b29351639653536250624091))).map Grid.toRows)
private def box5188_11_gram26_run16 : Option (Grid 12) := box5188_11_gram26_run16Rows.map Grid.ofRows
private theorem box5188_11_gram26_run16_eq : (box5188_11_gram26_run8.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365b265b793b29351639653536250624091)) = box5188_11_gram26_run16 := by decide +kernel

private def box5188_11_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram26_run16.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365))).map Grid.toRows)
private def box5188_11_gram26_run24 : Option (Grid 12) := box5188_11_gram26_run24Rows.map Grid.ofRows
private theorem box5188_11_gram26_run24_eq : (box5188_11_gram26_run16.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365)) = box5188_11_gram26_run24 := by decide +kernel

private def box5188_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram26_run24.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362))).map Grid.toRows)
private def box5188_11_gram26_run32 : Option (Grid 12) := box5188_11_gram26_run32Rows.map Grid.ofRows
private theorem box5188_11_gram26_run32_eq : (box5188_11_gram26_run24.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362)) = box5188_11_gram26_run32 := by decide +kernel

private def box5188_11_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram26_run32.bind (run row5188Orientation.signs 6 0x21b6b194b293b4515490b470))).map Grid.toRows)
private def box5188_11_gram26_run40 : Option (Grid 12) := box5188_11_gram26_run40Rows.map Grid.ofRows
private theorem box5188_11_gram26_run40_eq : (box5188_11_gram26_run32.bind (run row5188Orientation.signs 6 0x21b6b194b293b4515490b470)) = box5188_11_gram26_run40 := by decide +kernel

private theorem box5188_11_gram26_run : box5188_11_gram25_left.bind (run row5188Orientation.signs 46 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365b265b793b2935163965353625062409165219620b396b195b36553925192509253629652905296329132903265215120) = box5188_11_gram26_run40 :=
  run_from_eq row5188Orientation.signs 8 38 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365b265b793b2935163965353625062409165219620b396b195b36553925192509253629652905296329132903265215120 box5188_11_gram26_run0_eq (run_from_eq row5188Orientation.signs 8 30 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365b265b793b2935163965353625062409165219620b396b195b365539251925092 box5188_11_gram26_run8_eq (run_from_eq row5188Orientation.signs 8 22 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365b265b793b29351639653536250624091 box5188_11_gram26_run16_eq (run_from_eq row5188Orientation.signs 8 14 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365 box5188_11_gram26_run24_eq (run_from_eq row5188Orientation.signs 8 6 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362 box5188_11_gram26_run32_eq (box5188_11_gram26_run40_eq)))))

def box5188_11_gram26 : Tree 12 := .close 46 0x21b6b194b293b4515490b470b396b165b065b194b793516396535362b0625062965290526521b487b396b365b265b793b2935163965353625062409165219620b396b195b36553925192509253629652905296329132903265215120
private theorem box5188_11_gram26_checked : box5188_11_gram26.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box5188_11_gram26_run (by decide +kernel)

private def box5188_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram25_right.bind (run row5188Orientation.signs 8 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b26554937243506265214321729575405120549342935492536250624031652143215120429350626521432142904295519250929052913290325120))).map Grid.toRows)
private def box5188_11_gram27_run0 : Option (Grid 12) := box5188_11_gram27_run0Rows.map Grid.ofRows
private theorem box5188_11_gram27_run0_eq : (box5188_11_gram25_right.bind (run row5188Orientation.signs 8 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b26554937243506265214321729575405120549342935492536250624031652143215120429350626521432142904295519250929052913290325120)) = box5188_11_gram27_run0 := by decide +kernel

private def box5188_11_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram27_run0.bind (run row5188Orientation.signs 8 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b265549372435062652143217295754051205493429354925362506240316521432151204293506265214321))).map Grid.toRows)
private def box5188_11_gram27_run8 : Option (Grid 12) := box5188_11_gram27_run8Rows.map Grid.ofRows
private theorem box5188_11_gram27_run8_eq : (box5188_11_gram27_run0.bind (run row5188Orientation.signs 8 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b265549372435062652143217295754051205493429354925362506240316521432151204293506265214321)) = box5188_11_gram27_run8 := by decide +kernel

private def box5188_11_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram27_run8.bind (run row5188Orientation.signs 8 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b2655493724350626521432172957540512054934293549253625062))).map Grid.toRows)
private def box5188_11_gram27_run16 : Option (Grid 12) := box5188_11_gram27_run16Rows.map Grid.ofRows
private theorem box5188_11_gram27_run16_eq : (box5188_11_gram27_run8.bind (run row5188Orientation.signs 8 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b2655493724350626521432172957540512054934293549253625062)) = box5188_11_gram27_run16 := by decide +kernel

private def box5188_11_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram27_run16.bind (run row5188Orientation.signs 8 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b26554937243506265214321))).map Grid.toRows)
private def box5188_11_gram27_run24 : Option (Grid 12) := box5188_11_gram27_run24Rows.map Grid.ofRows
private theorem box5188_11_gram27_run24_eq : (box5188_11_gram27_run16.bind (run row5188Orientation.signs 8 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b26554937243506265214321)) = box5188_11_gram27_run24 := by decide +kernel

private def box5188_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram27_run24.bind (run row5188Orientation.signs 8 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120))).map Grid.toRows)
private def box5188_11_gram27_run32 : Option (Grid 12) := box5188_11_gram27_run32Rows.map Grid.ofRows
private theorem box5188_11_gram27_run32_eq : (box5188_11_gram27_run24.bind (run row5188Orientation.signs 8 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120)) = box5188_11_gram27_run32 := by decide +kernel

private def box5188_11_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram27_run32.bind (run row5188Orientation.signs 8 0xb4874271b721b194b4877132b721b19472435362))).map Grid.toRows)
private def box5188_11_gram27_run40 : Option (Grid 12) := box5188_11_gram27_run40Rows.map Grid.ofRows
private theorem box5188_11_gram27_run40_eq : (box5188_11_gram27_run32.bind (run row5188Orientation.signs 8 0xb4874271b721b194b4877132b721b19472435362)) = box5188_11_gram27_run40 := by decide +kernel

private def box5188_11_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram27_run40.bind (run row5188Orientation.signs 2 0xb4874271))).map Grid.toRows)
private def box5188_11_gram27_run48 : Option (Grid 12) := box5188_11_gram27_run48Rows.map Grid.ofRows
private theorem box5188_11_gram27_run48_eq : (box5188_11_gram27_run40.bind (run row5188Orientation.signs 2 0xb4874271)) = box5188_11_gram27_run48 := by decide +kernel

private theorem box5188_11_gram27_run : box5188_11_gram25_right.bind (run row5188Orientation.signs 50 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b26554937243506265214321729575405120549342935492536250624031652143215120429350626521432142904295519250929052913290325120) = box5188_11_gram27_run48 :=
  run_from_eq row5188Orientation.signs 8 42 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b26554937243506265214321729575405120549342935492536250624031652143215120429350626521432142904295519250929052913290325120 box5188_11_gram27_run0_eq (run_from_eq row5188Orientation.signs 8 34 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b265549372435062652143217295754051205493429354925362506240316521432151204293506265214321 box5188_11_gram27_run8_eq (run_from_eq row5188Orientation.signs 8 26 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b2655493724350626521432172957540512054934293549253625062 box5188_11_gram27_run16_eq (run_from_eq row5188Orientation.signs 8 18 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b26554937243506265214321 box5188_11_gram27_run24_eq (run_from_eq row5188Orientation.signs 8 10 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120 box5188_11_gram27_run32_eq (run_from_eq row5188Orientation.signs 8 2 0xb4874271b721b194b4877132b721b19472435362 box5188_11_gram27_run40_eq (box5188_11_gram27_run48_eq))))))

private def box5188_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram27_run48 0 0 3 9 (-46684928991430) false).map Grid.toRows)
private def box5188_11_gram27_left : Option (Grid 12) := box5188_11_gram27_leftRows.map Grid.ofRows
private theorem box5188_11_gram27_left_eq : splitChild? row5188Orientation.signs box5188_11_gram27_run48 0 0 3 9 (-46684928991430) false = box5188_11_gram27_left := by decide +kernel

private def box5188_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram27_run48 0 0 3 9 (-46684928991430) true).map Grid.toRows)
private def box5188_11_gram27_right : Option (Grid 12) := box5188_11_gram27_rightRows.map Grid.ofRows
private theorem box5188_11_gram27_right_eq : splitChild? row5188Orientation.signs box5188_11_gram27_run48 0 0 3 9 (-46684928991430) true = box5188_11_gram27_right := by decide +kernel

private def box5188_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram27_left.bind (run row5188Orientation.signs 8 0xb165b154549351635362b152615251326521539751929132))).map Grid.toRows)
private def box5188_11_gram28_run0 : Option (Grid 12) := box5188_11_gram28_run0Rows.map Grid.ofRows
private theorem box5188_11_gram28_run0_eq : (box5188_11_gram27_left.bind (run row5188Orientation.signs 8 0xb165b154549351635362b152615251326521539751929132)) = box5188_11_gram28_run0 := by decide +kernel

private def box5188_11_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram28_run0.bind (run row5188Orientation.signs 4 0xb165b15454935163))).map Grid.toRows)
private def box5188_11_gram28_run8 : Option (Grid 12) := box5188_11_gram28_run8Rows.map Grid.ofRows
private theorem box5188_11_gram28_run8_eq : (box5188_11_gram28_run0.bind (run row5188Orientation.signs 4 0xb165b15454935163)) = box5188_11_gram28_run8 := by decide +kernel

private theorem box5188_11_gram28_run : box5188_11_gram27_left.bind (run row5188Orientation.signs 12 0xb165b154549351635362b152615251326521539751929132) = box5188_11_gram28_run8 :=
  run_from_eq row5188Orientation.signs 8 4 0xb165b154549351635362b152615251326521539751929132 box5188_11_gram28_run0_eq (box5188_11_gram28_run8_eq)

def box5188_11_gram28 : Tree 12 := .close 12 0xb165b154549351635362b152615251326521539751929132
private theorem box5188_11_gram28_checked : box5188_11_gram28.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box5188_11_gram28_run (by decide +kernel)

private def box5188_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram27_right.bind (run row5188Orientation.signs 8 0x5194915491b251b2b152b261b251b1955194b15454935392519291324321))).map Grid.toRows)
private def box5188_11_gram29_run0 : Option (Grid 12) := box5188_11_gram29_run0Rows.map Grid.ofRows
private theorem box5188_11_gram29_run0_eq : (box5188_11_gram27_right.bind (run row5188Orientation.signs 8 0x5194915491b251b2b152b261b251b1955194b15454935392519291324321)) = box5188_11_gram29_run0 := by decide +kernel

private def box5188_11_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram29_run0.bind (run row5188Orientation.signs 7 0x5194915491b251b2b152b261b251))).map Grid.toRows)
private def box5188_11_gram29_run8 : Option (Grid 12) := box5188_11_gram29_run8Rows.map Grid.ofRows
private theorem box5188_11_gram29_run8_eq : (box5188_11_gram29_run0.bind (run row5188Orientation.signs 7 0x5194915491b251b2b152b261b251)) = box5188_11_gram29_run8 := by decide +kernel

private theorem box5188_11_gram29_run : box5188_11_gram27_right.bind (run row5188Orientation.signs 15 0x5194915491b251b2b152b261b251b1955194b15454935392519291324321) = box5188_11_gram29_run8 :=
  run_from_eq row5188Orientation.signs 8 7 0x5194915491b251b2b152b261b251b1955194b15454935392519291324321 box5188_11_gram29_run0_eq (box5188_11_gram29_run8_eq)

def box5188_11_gram29 : Tree 12 := .close 15 0x5194915491b251b2b152b261b251b1955194b15454935392519291324321
private theorem box5188_11_gram29_checked : box5188_11_gram29.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram29_run (by decide +kernel)

def box5188_11_gram27 : Tree 12 := .split 50 0xb4874271b721b194b4877132b721b194724353624321b4874271b7216521b19471325120b495b195b26554937243506265214321729575405120549342935492536250624031652143215120429350626521432142904295519250929052913290325120 3 9 (-46684928991430) box5188_11_gram28 box5188_11_gram29
private theorem box5188_11_gram27_checked : box5188_11_gram27.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box5188_11_gram27_run box5188_11_gram27_left_eq box5188_11_gram27_right_eq box5188_11_gram28_checked box5188_11_gram29_checked

def box5188_11_gram25 : Tree 12 := .split 19 0x2130506260323261652161302130512060323261216390635192506296329132613260322130 2 9 (47885108687234) box5188_11_gram26 box5188_11_gram27
private theorem box5188_11_gram25_checked : box5188_11_gram25.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram25_run box5188_11_gram25_left_eq box5188_11_gram25_right_eq box5188_11_gram26_checked box5188_11_gram27_checked

private def box5188_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram24_right.bind (run row5188Orientation.signs 8 0x6132425142902130512032105062905240316521432121306032425151204210321051925062913290326032652121305120321090635192506260329621213032102130))).map Grid.toRows)
private def box5188_11_gram30_run0 : Option (Grid 12) := box5188_11_gram30_run0Rows.map Grid.ofRows
private theorem box5188_11_gram30_run0_eq : (box5188_11_gram24_right.bind (run row5188Orientation.signs 8 0x6132425142902130512032105062905240316521432121306032425151204210321051925062913290326032652121305120321090635192506260329621213032102130)) = box5188_11_gram30_run0 := by decide +kernel

private def box5188_11_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram30_run0.bind (run row5188Orientation.signs 8 0x61324251429021305120321050629052403165214321213060324251512042103210519250629132903260326521213051203210))).map Grid.toRows)
private def box5188_11_gram30_run8 : Option (Grid 12) := box5188_11_gram30_run8Rows.map Grid.ofRows
private theorem box5188_11_gram30_run8_eq : (box5188_11_gram30_run0.bind (run row5188Orientation.signs 8 0x61324251429021305120321050629052403165214321213060324251512042103210519250629132903260326521213051203210)) = box5188_11_gram30_run8 := by decide +kernel

private def box5188_11_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram30_run8.bind (run row5188Orientation.signs 8 0x613242514290213051203210506290524031652143212130603242515120421032105192))).map Grid.toRows)
private def box5188_11_gram30_run16 : Option (Grid 12) := box5188_11_gram30_run16Rows.map Grid.ofRows
private theorem box5188_11_gram30_run16_eq : (box5188_11_gram30_run8.bind (run row5188Orientation.signs 8 0x613242514290213051203210506290524031652143212130603242515120421032105192)) = box5188_11_gram30_run16 := by decide +kernel

private def box5188_11_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram30_run16.bind (run row5188Orientation.signs 8 0x6132425142902130512032105062905240316521))).map Grid.toRows)
private def box5188_11_gram30_run24 : Option (Grid 12) := box5188_11_gram30_run24Rows.map Grid.ofRows
private theorem box5188_11_gram30_run24_eq : (box5188_11_gram30_run16.bind (run row5188Orientation.signs 8 0x6132425142902130512032105062905240316521)) = box5188_11_gram30_run24 := by decide +kernel

private def box5188_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram30_run24.bind (run row5188Orientation.signs 2 0x61324251))).map Grid.toRows)
private def box5188_11_gram30_run32 : Option (Grid 12) := box5188_11_gram30_run32Rows.map Grid.ofRows
private theorem box5188_11_gram30_run32_eq : (box5188_11_gram30_run24.bind (run row5188Orientation.signs 2 0x61324251)) = box5188_11_gram30_run32 := by decide +kernel

private theorem box5188_11_gram30_run : box5188_11_gram24_right.bind (run row5188Orientation.signs 34 0x6132425142902130512032105062905240316521432121306032425151204210321051925062913290326032652121305120321090635192506260329621213032102130) = box5188_11_gram30_run32 :=
  run_from_eq row5188Orientation.signs 8 26 0x6132425142902130512032105062905240316521432121306032425151204210321051925062913290326032652121305120321090635192506260329621213032102130 box5188_11_gram30_run0_eq (run_from_eq row5188Orientation.signs 8 18 0x61324251429021305120321050629052403165214321213060324251512042103210519250629132903260326521213051203210 box5188_11_gram30_run8_eq (run_from_eq row5188Orientation.signs 8 10 0x613242514290213051203210506290524031652143212130603242515120421032105192 box5188_11_gram30_run16_eq (run_from_eq row5188Orientation.signs 8 2 0x6132425142902130512032105062905240316521 box5188_11_gram30_run24_eq (box5188_11_gram30_run32_eq))))

private def box5188_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram30_run32 0 0 2 9 (47885108687234) false).map Grid.toRows)
private def box5188_11_gram30_left : Option (Grid 12) := box5188_11_gram30_leftRows.map Grid.ofRows
private theorem box5188_11_gram30_left_eq : splitChild? row5188Orientation.signs box5188_11_gram30_run32 0 0 2 9 (47885108687234) false = box5188_11_gram30_left := by decide +kernel

private def box5188_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram30_run32 0 0 2 9 (47885108687234) true).map Grid.toRows)
private def box5188_11_gram30_right : Option (Grid 12) := box5188_11_gram30_rightRows.map Grid.ofRows
private theorem box5188_11_gram30_right_eq : splitChild? row5188Orientation.signs box5188_11_gram30_run32 0 0 2 9 (47885108687234) true = box5188_11_gram30_right := by decide +kernel

private def box5188_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram30_left.bind (run row5188Orientation.signs 8 0xb165b194b453539261529132652143215490429093205320b396b1955192509296529052963291329032))).map Grid.toRows)
private def box5188_11_gram31_run0 : Option (Grid 12) := box5188_11_gram31_run0Rows.map Grid.ofRows
private theorem box5188_11_gram31_run0_eq : (box5188_11_gram30_left.bind (run row5188Orientation.signs 8 0xb165b194b453539261529132652143215490429093205320b396b1955192509296529052963291329032)) = box5188_11_gram31_run0 := by decide +kernel

private def box5188_11_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram31_run0.bind (run row5188Orientation.signs 8 0xb165b194b453539261529132652143215490429093205320b396))).map Grid.toRows)
private def box5188_11_gram31_run8 : Option (Grid 12) := box5188_11_gram31_run8Rows.map Grid.ofRows
private theorem box5188_11_gram31_run8_eq : (box5188_11_gram31_run0.bind (run row5188Orientation.signs 8 0xb165b194b453539261529132652143215490429093205320b396)) = box5188_11_gram31_run8 := by decide +kernel

private def box5188_11_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram31_run8.bind (run row5188Orientation.signs 5 0xb165b194b45353926152))).map Grid.toRows)
private def box5188_11_gram31_run16 : Option (Grid 12) := box5188_11_gram31_run16Rows.map Grid.ofRows
private theorem box5188_11_gram31_run16_eq : (box5188_11_gram31_run8.bind (run row5188Orientation.signs 5 0xb165b194b45353926152)) = box5188_11_gram31_run16 := by decide +kernel

private theorem box5188_11_gram31_run : box5188_11_gram30_left.bind (run row5188Orientation.signs 21 0xb165b194b453539261529132652143215490429093205320b396b1955192509296529052963291329032) = box5188_11_gram31_run16 :=
  run_from_eq row5188Orientation.signs 8 13 0xb165b194b453539261529132652143215490429093205320b396b1955192509296529052963291329032 box5188_11_gram31_run0_eq (run_from_eq row5188Orientation.signs 8 5 0xb165b194b453539261529132652143215490429093205320b396 box5188_11_gram31_run8_eq (box5188_11_gram31_run16_eq))

def box5188_11_gram31 : Tree 12 := .close 21 0xb165b194b453539261529132652143215490429093205320b396b1955192509296529052963291329032
private theorem box5188_11_gram31_checked : box5188_11_gram31.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box5188_11_gram31_run (by decide +kernel)

private def box5188_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram30_right.bind (run row5188Orientation.signs 8 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152645165214321512064b9b495b365b2655493429354925062652143214230532042955392519250926452963291324321))).map Grid.toRows)
private def box5188_11_gram32_run0 : Option (Grid 12) := box5188_11_gram32_run0Rows.map Grid.ofRows
private theorem box5188_11_gram32_run0_eq : (box5188_11_gram30_right.bind (run row5188Orientation.signs 8 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152645165214321512064b9b495b365b2655493429354925062652143214230532042955392519250926452963291324321)) = box5188_11_gram32_run0 := by decide +kernel

private def box5188_11_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram32_run0.bind (run row5188Orientation.signs 8 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152645165214321512064b9b495b365b26554934293549250626521432142305320))).map Grid.toRows)
private def box5188_11_gram32_run8 : Option (Grid 12) := box5188_11_gram32_run8Rows.map Grid.ofRows
private theorem box5188_11_gram32_run8_eq : (box5188_11_gram32_run0.bind (run row5188Orientation.signs 8 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152645165214321512064b9b495b365b26554934293549250626521432142305320)) = box5188_11_gram32_run8 := by decide +kernel

private def box5188_11_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram32_run8.bind (run row5188Orientation.signs 8 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152645165214321512064b9b495b365b265))).map Grid.toRows)
private def box5188_11_gram32_run16 : Option (Grid 12) := box5188_11_gram32_run16Rows.map Grid.ofRows
private theorem box5188_11_gram32_run16_eq : (box5188_11_gram32_run8.bind (run row5188Orientation.signs 8 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152645165214321512064b9b495b365b265)) = box5188_11_gram32_run16 := by decide +kernel

private def box5188_11_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram32_run16.bind (run row5188Orientation.signs 8 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152))).map Grid.toRows)
private def box5188_11_gram32_run24 : Option (Grid 12) := box5188_11_gram32_run24Rows.map Grid.ofRows
private theorem box5188_11_gram32_run24_eq : (box5188_11_gram32_run16.bind (run row5188Orientation.signs 8 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152)) = box5188_11_gram32_run24 := by decide +kernel

private def box5188_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram32_run24.bind (run row5188Orientation.signs 8 0x42b1b261426164514251652151b664b5))).map Grid.toRows)
private def box5188_11_gram32_run32 : Option (Grid 12) := box5188_11_gram32_run32Rows.map Grid.ofRows
private theorem box5188_11_gram32_run32_eq : (box5188_11_gram32_run24.bind (run row5188Orientation.signs 8 0x42b1b261426164514251652151b664b5)) = box5188_11_gram32_run32 := by decide +kernel

private theorem box5188_11_gram32_run : box5188_11_gram30_right.bind (run row5188Orientation.signs 40 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152645165214321512064b9b495b365b2655493429354925062652143214230532042955392519250926452963291324321) = box5188_11_gram32_run32 :=
  run_from_eq row5188Orientation.signs 8 32 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152645165214321512064b9b495b365b2655493429354925062652143214230532042955392519250926452963291324321 box5188_11_gram32_run0_eq (run_from_eq row5188Orientation.signs 8 24 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152645165214321512064b9b495b365b26554934293549250626521432142305320 box5188_11_gram32_run8_eq (run_from_eq row5188Orientation.signs 8 16 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152645165214321512064b9b495b365b265 box5188_11_gram32_run16_eq (run_from_eq row5188Orientation.signs 8 8 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152 box5188_11_gram32_run24_eq (box5188_11_gram32_run32_eq))))

def box5188_11_gram32 : Tree 12 := .close 40 0x42b1b261426164514251652151b664b561b5b465b165b19454934293b453b152645165214321512064b9b495b365b2655493429354925062652143214230532042955392519250926452963291324321
private theorem box5188_11_gram32_checked : box5188_11_gram32.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram32_run (by decide +kernel)

def box5188_11_gram30 : Tree 12 := .split 34 0x6132425142902130512032105062905240316521432121306032425151204210321051925062913290326032652121305120321090635192506260329621213032102130 2 9 (47885108687234) box5188_11_gram31 box5188_11_gram32
private theorem box5188_11_gram30_checked : box5188_11_gram30.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box5188_11_gram30_run box5188_11_gram30_left_eq box5188_11_gram30_right_eq box5188_11_gram31_checked box5188_11_gram32_checked

def box5188_11_gram24 : Tree 12 := .split 1 0x5397 2 3 (85062988375065) box5188_11_gram25 box5188_11_gram30
private theorem box5188_11_gram24_checked : box5188_11_gram24.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box5188_11_gram24_run box5188_11_gram24_left_eq box5188_11_gram24_right_eq box5188_11_gram25_checked box5188_11_gram30_checked

def box5188_11_gram16 : Tree 12 := .split 0 0x0 3 9 (-67873887577761) box5188_11_gram17 box5188_11_gram24
private theorem box5188_11_gram16_checked : box5188_11_gram16.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram16_run box5188_11_gram16_left_eq box5188_11_gram16_right_eq box5188_11_gram17_checked box5188_11_gram24_checked

private def box5188_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram15_right.bind (run row5188Orientation.signs 2 0x72954295))).map Grid.toRows)
private def box5188_11_gram33_run0 : Option (Grid 12) := box5188_11_gram33_run0Rows.map Grid.ofRows
private theorem box5188_11_gram33_run0_eq : (box5188_11_gram15_right.bind (run row5188Orientation.signs 2 0x72954295)) = box5188_11_gram33_run0 := by decide +kernel

private theorem box5188_11_gram33_run : box5188_11_gram15_right.bind (run row5188Orientation.signs 2 0x72954295) = box5188_11_gram33_run0 :=
  box5188_11_gram33_run0_eq

private def box5188_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram33_run0 0 0 3 9 (-67873887577761) false).map Grid.toRows)
private def box5188_11_gram33_left : Option (Grid 12) := box5188_11_gram33_leftRows.map Grid.ofRows
private theorem box5188_11_gram33_left_eq : splitChild? row5188Orientation.signs box5188_11_gram33_run0 0 0 3 9 (-67873887577761) false = box5188_11_gram33_left := by decide +kernel

private def box5188_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram33_run0 0 0 3 9 (-67873887577761) true).map Grid.toRows)
private def box5188_11_gram33_right : Option (Grid 12) := box5188_11_gram33_rightRows.map Grid.ofRows
private theorem box5188_11_gram33_right_eq : splitChild? row5188Orientation.signs box5188_11_gram33_run0 0 0 3 9 (-67873887577761) true = box5188_11_gram33_right := by decide +kernel

private def box5188_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram33_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_11_gram34_run0 : Option (Grid 12) := box5188_11_gram34_run0Rows.map Grid.ofRows
private theorem box5188_11_gram34_run0_eq : (box5188_11_gram33_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_11_gram34_run0 := by decide +kernel

private theorem box5188_11_gram34_run : box5188_11_gram33_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_11_gram34_run0 :=
  box5188_11_gram34_run0_eq

private def box5188_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram34_run0 0 0 2 3 (85062988375065) false).map Grid.toRows)
private def box5188_11_gram34_left : Option (Grid 12) := box5188_11_gram34_leftRows.map Grid.ofRows
private theorem box5188_11_gram34_left_eq : splitChild? row5188Orientation.signs box5188_11_gram34_run0 0 0 2 3 (85062988375065) false = box5188_11_gram34_left := by decide +kernel

private def box5188_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram34_run0 0 0 2 3 (85062988375065) true).map Grid.toRows)
private def box5188_11_gram34_right : Option (Grid 12) := box5188_11_gram34_rightRows.map Grid.ofRows
private theorem box5188_11_gram34_right_eq : splitChild? row5188Orientation.signs box5188_11_gram34_run0 0 0 2 3 (85062988375065) true = box5188_11_gram34_right := by decide +kernel

private def box5188_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram34_left.bind (run row5188Orientation.signs 8 0x7295729392737543549293725362652143214230213051205397329772957540729354925062514240314321423072433261403143214270613042106032326140314321421021634031432172302130))).map Grid.toRows)
private def box5188_11_gram35_run0 : Option (Grid 12) := box5188_11_gram35_run0Rows.map Grid.ofRows
private theorem box5188_11_gram35_run0_eq : (box5188_11_gram34_left.bind (run row5188Orientation.signs 8 0x7295729392737543549293725362652143214230213051205397329772957540729354925062514240314321423072433261403143214270613042106032326140314321421021634031432172302130)) = box5188_11_gram35_run0 := by decide +kernel

private def box5188_11_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram35_run0.bind (run row5188Orientation.signs 8 0x72957293927375435492937253626521432142302130512053973297729575407293549250625142403143214230724332614031432142706130421060323261))).map Grid.toRows)
private def box5188_11_gram35_run8 : Option (Grid 12) := box5188_11_gram35_run8Rows.map Grid.ofRows
private theorem box5188_11_gram35_run8_eq : (box5188_11_gram35_run0.bind (run row5188Orientation.signs 8 0x72957293927375435492937253626521432142302130512053973297729575407293549250625142403143214230724332614031432142706130421060323261)) = box5188_11_gram35_run8 := by decide +kernel

private def box5188_11_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram35_run8.bind (run row5188Orientation.signs 8 0x729572939273754354929372536265214321423021305120539732977295754072935492506251424031432142307243))).map Grid.toRows)
private def box5188_11_gram35_run16 : Option (Grid 12) := box5188_11_gram35_run16Rows.map Grid.ofRows
private theorem box5188_11_gram35_run16_eq : (box5188_11_gram35_run8.bind (run row5188Orientation.signs 8 0x729572939273754354929372536265214321423021305120539732977295754072935492506251424031432142307243)) = box5188_11_gram35_run16 := by decide +kernel

private def box5188_11_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram35_run16.bind (run row5188Orientation.signs 8 0x7295729392737543549293725362652143214230213051205397329772957540))).map Grid.toRows)
private def box5188_11_gram35_run24 : Option (Grid 12) := box5188_11_gram35_run24Rows.map Grid.ofRows
private theorem box5188_11_gram35_run24_eq : (box5188_11_gram35_run16.bind (run row5188Orientation.signs 8 0x7295729392737543549293725362652143214230213051205397329772957540)) = box5188_11_gram35_run24 := by decide +kernel

private def box5188_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram35_run24.bind (run row5188Orientation.signs 8 0x72957293927375435492937253626521))).map Grid.toRows)
private def box5188_11_gram35_run32 : Option (Grid 12) := box5188_11_gram35_run32Rows.map Grid.ofRows
private theorem box5188_11_gram35_run32_eq : (box5188_11_gram35_run24.bind (run row5188Orientation.signs 8 0x72957293927375435492937253626521)) = box5188_11_gram35_run32 := by decide +kernel

private theorem box5188_11_gram35_run : box5188_11_gram34_left.bind (run row5188Orientation.signs 40 0x7295729392737543549293725362652143214230213051205397329772957540729354925062514240314321423072433261403143214270613042106032326140314321421021634031432172302130) = box5188_11_gram35_run32 :=
  run_from_eq row5188Orientation.signs 8 32 0x7295729392737543549293725362652143214230213051205397329772957540729354925062514240314321423072433261403143214270613042106032326140314321421021634031432172302130 box5188_11_gram35_run0_eq (run_from_eq row5188Orientation.signs 8 24 0x72957293927375435492937253626521432142302130512053973297729575407293549250625142403143214230724332614031432142706130421060323261 box5188_11_gram35_run8_eq (run_from_eq row5188Orientation.signs 8 16 0x729572939273754354929372536265214321423021305120539732977295754072935492506251424031432142307243 box5188_11_gram35_run16_eq (run_from_eq row5188Orientation.signs 8 8 0x7295729392737543549293725362652143214230213051205397329772957540 box5188_11_gram35_run24_eq (box5188_11_gram35_run32_eq))))

def box5188_11_gram35 : Tree 12 := .close 40 0x7295729392737543549293725362652143214230213051205397329772957540729354925062514240314321423072433261403143214270613042106032326140314321421021634031432172302130
private theorem box5188_11_gram35_checked : box5188_11_gram35.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box5188_11_gram35_run (by decide +kernel)

private def box5188_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram34_right.bind (run row5188Orientation.signs 8 0x3297729592739253754353929372536265215397729572937543724354925362514265214321423051203210519250626032403143212130421032102130))).map Grid.toRows)
private def box5188_11_gram36_run0 : Option (Grid 12) := box5188_11_gram36_run0Rows.map Grid.ofRows
private theorem box5188_11_gram36_run0_eq : (box5188_11_gram34_right.bind (run row5188Orientation.signs 8 0x3297729592739253754353929372536265215397729572937543724354925362514265214321423051203210519250626032403143212130421032102130)) = box5188_11_gram36_run0 := by decide +kernel

private def box5188_11_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram36_run0.bind (run row5188Orientation.signs 8 0x32977295927392537543539293725362652153977295729375437243549253625142652143214230512032105192))).map Grid.toRows)
private def box5188_11_gram36_run8 : Option (Grid 12) := box5188_11_gram36_run8Rows.map Grid.ofRows
private theorem box5188_11_gram36_run8_eq : (box5188_11_gram36_run0.bind (run row5188Orientation.signs 8 0x32977295927392537543539293725362652153977295729375437243549253625142652143214230512032105192)) = box5188_11_gram36_run8 := by decide +kernel

private def box5188_11_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram36_run8.bind (run row5188Orientation.signs 8 0x329772959273925375435392937253626521539772957293754372435492))).map Grid.toRows)
private def box5188_11_gram36_run16 : Option (Grid 12) := box5188_11_gram36_run16Rows.map Grid.ofRows
private theorem box5188_11_gram36_run16_eq : (box5188_11_gram36_run8.bind (run row5188Orientation.signs 8 0x329772959273925375435392937253626521539772957293754372435492)) = box5188_11_gram36_run16 := by decide +kernel

private def box5188_11_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram36_run16.bind (run row5188Orientation.signs 7 0x3297729592739253754353929372))).map Grid.toRows)
private def box5188_11_gram36_run24 : Option (Grid 12) := box5188_11_gram36_run24Rows.map Grid.ofRows
private theorem box5188_11_gram36_run24_eq : (box5188_11_gram36_run16.bind (run row5188Orientation.signs 7 0x3297729592739253754353929372)) = box5188_11_gram36_run24 := by decide +kernel

private theorem box5188_11_gram36_run : box5188_11_gram34_right.bind (run row5188Orientation.signs 31 0x3297729592739253754353929372536265215397729572937543724354925362514265214321423051203210519250626032403143212130421032102130) = box5188_11_gram36_run24 :=
  run_from_eq row5188Orientation.signs 8 23 0x3297729592739253754353929372536265215397729572937543724354925362514265214321423051203210519250626032403143212130421032102130 box5188_11_gram36_run0_eq (run_from_eq row5188Orientation.signs 8 15 0x32977295927392537543539293725362652153977295729375437243549253625142652143214230512032105192 box5188_11_gram36_run8_eq (run_from_eq row5188Orientation.signs 8 7 0x329772959273925375435392937253626521539772957293754372435492 box5188_11_gram36_run16_eq (box5188_11_gram36_run24_eq)))

def box5188_11_gram36 : Tree 12 := .close 31 0x3297729592739253754353929372536265215397729572937543724354925362514265214321423051203210519250626032403143212130421032102130
private theorem box5188_11_gram36_checked : box5188_11_gram36.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram36_run (by decide +kernel)

def box5188_11_gram34 : Tree 12 := .split 1 0x5397 2 3 (85062988375065) box5188_11_gram35 box5188_11_gram36
private theorem box5188_11_gram34_checked : box5188_11_gram34.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram34_run box5188_11_gram34_left_eq box5188_11_gram34_right_eq box5188_11_gram35_checked box5188_11_gram36_checked

private def box5188_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram33_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_11_gram37_run0 : Option (Grid 12) := box5188_11_gram37_run0Rows.map Grid.ofRows
private theorem box5188_11_gram37_run0_eq : (box5188_11_gram33_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_11_gram37_run0 := by decide +kernel

private theorem box5188_11_gram37_run : box5188_11_gram33_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_11_gram37_run0 :=
  box5188_11_gram37_run0_eq

private def box5188_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram37_run0 0 0 2 3 (85062988375065) false).map Grid.toRows)
private def box5188_11_gram37_left : Option (Grid 12) := box5188_11_gram37_leftRows.map Grid.ofRows
private theorem box5188_11_gram37_left_eq : splitChild? row5188Orientation.signs box5188_11_gram37_run0 0 0 2 3 (85062988375065) false = box5188_11_gram37_left := by decide +kernel

private def box5188_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram37_run0 0 0 2 3 (85062988375065) true).map Grid.toRows)
private def box5188_11_gram37_right : Option (Grid 12) := box5188_11_gram37_rightRows.map Grid.ofRows
private theorem box5188_11_gram37_right_eq : splitChild? row5188Orientation.signs box5188_11_gram37_run0 0 0 2 3 (85062988375065) true = box5188_11_gram37_right := by decide +kernel

private def box5188_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram37_left.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b49572957594507454935163724354925392506296323261403143214293536265214321613051204210519421635062913260323261403143212130))).map Grid.toRows)
private def box5188_11_gram38_run0 : Option (Grid 12) := box5188_11_gram38_run0Rows.map Grid.ofRows
private theorem box5188_11_gram38_run0_eq : (box5188_11_gram37_left.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b49572957594507454935163724354925392506296323261403143214293536265214321613051204210519421635062913260323261403143212130)) = box5188_11_gram38_run0 := by decide +kernel

private def box5188_11_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram38_run0.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b495729575945074549351637243549253925062963232614031432142935362652143216130512042105194))).map Grid.toRows)
private def box5188_11_gram38_run8 : Option (Grid 12) := box5188_11_gram38_run8Rows.map Grid.ofRows
private theorem box5188_11_gram38_run8_eq : (box5188_11_gram38_run0.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b495729575945074549351637243549253925062963232614031432142935362652143216130512042105194)) = box5188_11_gram38_run8 := by decide +kernel

private def box5188_11_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram38_run8.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b4957295759450745493516372435492539250629632326140314321))).map Grid.toRows)
private def box5188_11_gram38_run16 : Option (Grid 12) := box5188_11_gram38_run16Rows.map Grid.ofRows
private theorem box5188_11_gram38_run16_eq : (box5188_11_gram38_run8.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b4957295759450745493516372435492539250629632326140314321)) = box5188_11_gram38_run16 := by decide +kernel

private def box5188_11_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram38_run16.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b49572957594507454935163))).map Grid.toRows)
private def box5188_11_gram38_run24 : Option (Grid 12) := box5188_11_gram38_run24Rows.map Grid.ofRows
private theorem box5188_11_gram38_run24_eq : (box5188_11_gram38_run16.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b49572957594507454935163)) = box5188_11_gram38_run24 := by decide +kernel

private def box5188_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram38_run24.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b19453747432713260323261432142707540))).map Grid.toRows)
private def box5188_11_gram38_run32 : Option (Grid 12) := box5188_11_gram38_run32Rows.map Grid.ofRows
private theorem box5188_11_gram38_run32_eq : (box5188_11_gram38_run24.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b19453747432713260323261432142707540)) = box5188_11_gram38_run32 := by decide +kernel

private def box5188_11_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram38_run32.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194))).map Grid.toRows)
private def box5188_11_gram38_run40 : Option (Grid 12) := box5188_11_gram38_run40Rows.map Grid.ofRows
private theorem box5188_11_gram38_run40_eq : (box5188_11_gram38_run32.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194)) = box5188_11_gram38_run40 := by decide +kernel

private def box5188_11_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram38_run40.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271))).map Grid.toRows)
private def box5188_11_gram38_run48 : Option (Grid 12) := box5188_11_gram38_run48Rows.map Grid.ofRows
private theorem box5188_11_gram38_run48_eq : (box5188_11_gram38_run40.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271)) = box5188_11_gram38_run48 := by decide +kernel

private def box5188_11_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram38_run48.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763))).map Grid.toRows)
private def box5188_11_gram38_run56 : Option (Grid 12) := box5188_11_gram38_run56Rows.map Grid.ofRows
private theorem box5188_11_gram38_run56_eq : (box5188_11_gram38_run48.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763)) = box5188_11_gram38_run56 := by decide +kernel

private def box5188_11_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram38_run56.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132))).map Grid.toRows)
private def box5188_11_gram38_run64 : Option (Grid 12) := box5188_11_gram38_run64Rows.map Grid.ofRows
private theorem box5188_11_gram38_run64_eq : (box5188_11_gram38_run56.bind (run row5188Orientation.signs 8 0xb651652151b6b1655174b1545142b13271325132)) = box5188_11_gram38_run64 := by decide +kernel

private def box5188_11_gram38_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram38_run64.bind (run row5188Orientation.signs 2 0xb6516521))).map Grid.toRows)
private def box5188_11_gram38_run72 : Option (Grid 12) := box5188_11_gram38_run72Rows.map Grid.ofRows
private theorem box5188_11_gram38_run72_eq : (box5188_11_gram38_run64.bind (run row5188Orientation.signs 2 0xb6516521)) = box5188_11_gram38_run72 := by decide +kernel

private theorem box5188_11_gram38_run : box5188_11_gram37_left.bind (run row5188Orientation.signs 74 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b49572957594507454935163724354925392506296323261403143214293536265214321613051204210519421635062913260323261403143212130) = box5188_11_gram38_run72 :=
  run_from_eq row5188Orientation.signs 8 66 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b49572957594507454935163724354925392506296323261403143214293536265214321613051204210519421635062913260323261403143212130 box5188_11_gram38_run0_eq (run_from_eq row5188Orientation.signs 8 58 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b495729575945074549351637243549253925062963232614031432142935362652143216130512042105194 box5188_11_gram38_run8_eq (run_from_eq row5188Orientation.signs 8 50 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b4957295759450745493516372435492539250629632326140314321 box5188_11_gram38_run16_eq (run_from_eq row5188Orientation.signs 8 42 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b49572957594507454935163 box5188_11_gram38_run24_eq (run_from_eq row5188Orientation.signs 8 34 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b19453747432713260323261432142707540 box5188_11_gram38_run32_eq (run_from_eq row5188Orientation.signs 8 26 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194 box5188_11_gram38_run40_eq (run_from_eq row5188Orientation.signs 8 18 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271 box5188_11_gram38_run48_eq (run_from_eq row5188Orientation.signs 8 10 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763 box5188_11_gram38_run56_eq (run_from_eq row5188Orientation.signs 8 2 0xb651652151b6b1655174b1545142b13271325132 box5188_11_gram38_run64_eq (box5188_11_gram38_run72_eq)))))))))

def box5188_11_gram38 : Tree 12 := .close 74 0xb651652151b6b1655174b1545142b13271325132b2616521b2655374b1545493b173b763b4537243539243727142514274324271326176214321613021307295b394b194537474327132603232614321427075402130b396b49572957594507454935163724354925392506296323261403143214293536265214321613051204210519421635062913260323261403143212130
private theorem box5188_11_gram38_checked : box5188_11_gram38.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box5188_11_gram38_run (by decide +kernel)

private def box5188_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram37_right.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b49572957594549372435392519253625142403196216521542143214230213051203210506291326032403143214021213042103210519291322130))).map Grid.toRows)
private def box5188_11_gram39_run0 : Option (Grid 12) := box5188_11_gram39_run0Rows.map Grid.ofRows
private theorem box5188_11_gram39_run0_eq : (box5188_11_gram37_right.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b49572957594549372435392519253625142403196216521542143214230213051203210506291326032403143214021213042103210519291322130)) = box5188_11_gram39_run0 := by decide +kernel

private def box5188_11_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram39_run0.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b495729575945493724353925192536251424031962165215421432142302130512032105062913260324031))).map Grid.toRows)
private def box5188_11_gram39_run8 : Option (Grid 12) := box5188_11_gram39_run8Rows.map Grid.ofRows
private theorem box5188_11_gram39_run8_eq : (box5188_11_gram39_run0.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b495729575945493724353925192536251424031962165215421432142302130512032105062913260324031)) = box5188_11_gram39_run8 := by decide +kernel

private def box5188_11_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram39_run8.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b4957295759454937243539251925362514240319621652154214321))).map Grid.toRows)
private def box5188_11_gram39_run16 : Option (Grid 12) := box5188_11_gram39_run16Rows.map Grid.ofRows
private theorem box5188_11_gram39_run16_eq : (box5188_11_gram39_run8.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b4957295759454937243539251925362514240319621652154214321)) = box5188_11_gram39_run16 := by decide +kernel

private def box5188_11_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram39_run16.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b49572957594549372435392))).map Grid.toRows)
private def box5188_11_gram39_run24 : Option (Grid 12) := box5188_11_gram39_run24Rows.map Grid.ofRows
private theorem box5188_11_gram39_run24_eq : (box5188_11_gram39_run16.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b49572957594549372435392)) = box5188_11_gram39_run24 := by decide +kernel

private def box5188_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram39_run24.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b194537450745493754370439172506271425142913271326032403240316521432142302130))).map Grid.toRows)
private def box5188_11_gram39_run32 : Option (Grid 12) := box5188_11_gram39_run32Rows.map Grid.ofRows
private theorem box5188_11_gram39_run32_eq : (box5188_11_gram39_run24.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b194537450745493754370439172506271425142913271326032403240316521432142302130)) = box5188_11_gram39_run32 := by decide +kernel

private def box5188_11_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram39_run32.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132))).map Grid.toRows)
private def box5188_11_gram39_run40 : Option (Grid 12) := box5188_11_gram39_run40Rows.map Grid.ofRows
private theorem box5188_11_gram39_run40_eq : (box5188_11_gram39_run32.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132)) = box5188_11_gram39_run40 := by decide +kernel

private def box5188_11_gram39_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram39_run40.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b19453745074))).map Grid.toRows)
private def box5188_11_gram39_run48 : Option (Grid 12) := box5188_11_gram39_run48Rows.map Grid.ofRows
private theorem box5188_11_gram39_run48_eq : (box5188_11_gram39_run40.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b19453745074)) = box5188_11_gram39_run48 := by decide +kernel

private def box5188_11_gram39_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram39_run48.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b2616521742143214230213053203210))).map Grid.toRows)
private def box5188_11_gram39_run56 : Option (Grid 12) := box5188_11_gram39_run56Rows.map Grid.ofRows
private theorem box5188_11_gram39_run56_eq : (box5188_11_gram39_run48.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b2616521742143214230213053203210)) = box5188_11_gram39_run56 := by decide +kernel

private def box5188_11_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram39_run56.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132))).map Grid.toRows)
private def box5188_11_gram39_run64 : Option (Grid 12) := box5188_11_gram39_run64Rows.map Grid.ofRows
private theorem box5188_11_gram39_run64_eq : (box5188_11_gram39_run56.bind (run row5188Orientation.signs 8 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132)) = box5188_11_gram39_run64 := by decide +kernel

private def box5188_11_gram39_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram39_run64.bind (run row5188Orientation.signs 7 0x60526032503265b1b561b1655374))).map Grid.toRows)
private def box5188_11_gram39_run72 : Option (Grid 12) := box5188_11_gram39_run72Rows.map Grid.ofRows
private theorem box5188_11_gram39_run72_eq : (box5188_11_gram39_run64.bind (run row5188Orientation.signs 7 0x60526032503265b1b561b1655374)) = box5188_11_gram39_run72 := by decide +kernel

private theorem box5188_11_gram39_run : box5188_11_gram37_right.bind (run row5188Orientation.signs 79 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b49572957594549372435392519253625142403196216521542143214230213051203210506291326032403143214021213042103210519291322130) = box5188_11_gram39_run72 :=
  run_from_eq row5188Orientation.signs 8 71 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b49572957594549372435392519253625142403196216521542143214230213051203210506291326032403143214021213042103210519291322130 box5188_11_gram39_run0_eq (run_from_eq row5188Orientation.signs 8 63 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b495729575945493724353925192536251424031962165215421432142302130512032105062913260324031 box5188_11_gram39_run8_eq (run_from_eq row5188Orientation.signs 8 55 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b4957295759454937243539251925362514240319621652154214321 box5188_11_gram39_run16_eq (run_from_eq row5188Orientation.signs 8 47 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b49572957594549372435392 box5188_11_gram39_run24_eq (run_from_eq row5188Orientation.signs 8 39 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b194537450745493754370439172506271425142913271326032403240316521432142302130 box5188_11_gram39_run32_eq (run_from_eq row5188Orientation.signs 8 31 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132 box5188_11_gram39_run40_eq (run_from_eq row5188Orientation.signs 8 23 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b19453745074 box5188_11_gram39_run48_eq (run_from_eq row5188Orientation.signs 8 15 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b2616521742143214230213053203210 box5188_11_gram39_run56_eq (run_from_eq row5188Orientation.signs 8 7 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132 box5188_11_gram39_run64_eq (box5188_11_gram39_run72_eq)))))))))

def box5188_11_gram39 : Tree 12 := .close 79 0x60526032503265b1b561b1655374b154b4935493b45375435043b1325132b26165217421432142302130532032107295b195b365b265b394b1945374507454937543704391725062714251429132713260324032403165214321423021303210b396b49572957594549372435392519253625142403196216521542143214230213051203210506291326032403143214021213042103210519291322130
private theorem box5188_11_gram39_checked : box5188_11_gram39.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram39_run (by decide +kernel)

def box5188_11_gram37 : Tree 12 := .split 1 0x5397 2 3 (85062988375065) box5188_11_gram38 box5188_11_gram39
private theorem box5188_11_gram37_checked : box5188_11_gram37.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box5188_11_gram37_run box5188_11_gram37_left_eq box5188_11_gram37_right_eq box5188_11_gram38_checked box5188_11_gram39_checked

def box5188_11_gram33 : Tree 12 := .split 2 0x72954295 3 9 (-67873887577761) box5188_11_gram34 box5188_11_gram37
private theorem box5188_11_gram33_checked : box5188_11_gram33.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box5188_11_gram33_run box5188_11_gram33_left_eq box5188_11_gram33_right_eq box5188_11_gram34_checked box5188_11_gram37_checked

def box5188_11_gram15 : Tree 12 := .split 0 0x0 2 9 (70274246969371) box5188_11_gram16 box5188_11_gram33
theorem box5188_11_gram15_checked : box5188_11_gram15.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box5188_11_gram15_run box5188_11_gram15_left_eq box5188_11_gram15_right_eq box5188_11_gram16_checked box5188_11_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

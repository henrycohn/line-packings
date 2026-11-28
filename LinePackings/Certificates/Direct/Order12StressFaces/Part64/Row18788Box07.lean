module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box18788_7_start : Option (Grid 12) := box18788_7_startRows.map Grid.ofRows
private theorem box18788_7_start_eq : (some (angleStart row18788Pattern row18788Cuts (206373934487043, 206743370393976))) = box18788_7_start := by decide +kernel

private def box18788_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_start.bind (run row18788Orientation.signs 16 0x6152653232102153213032102153213032102153213032106153215321303210))).map Grid.toRows)
private def box18788_7_gram0_run0 : Option (Grid 12) := box18788_7_gram0_run0Rows.map Grid.ofRows
private theorem box18788_7_gram0_run0_eq : (box18788_7_start.bind (run row18788Orientation.signs 16 0x6152653232102153213032102153213032102153213032106153215321303210)) = box18788_7_gram0_run0 := by decide +kernel

private theorem box18788_7_gram0_run : box18788_7_start.bind (run row18788Orientation.signs 16 0x6152653232102153213032102153213032102153213032106153215321303210) = box18788_7_gram0_run0 :=
  box18788_7_gram0_run0_eq

private def box18788_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram0_run0 0 0 4 5 (116139792878994) false).map Grid.toRows)
private def box18788_7_gram0_left : Option (Grid 12) := box18788_7_gram0_leftRows.map Grid.ofRows
private theorem box18788_7_gram0_left_eq : splitChild? row18788Orientation.signs box18788_7_gram0_run0 0 0 4 5 (116139792878994) false = box18788_7_gram0_left := by decide +kernel

private def box18788_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram0_run0 0 0 4 5 (116139792878994) true).map Grid.toRows)
private def box18788_7_gram0_right : Option (Grid 12) := box18788_7_gram0_rightRows.map Grid.ofRows
private theorem box18788_7_gram0_right_eq : splitChild? row18788Orientation.signs box18788_7_gram0_run0 0 0 4 5 (116139792878994) true = box18788_7_gram0_right := by decide +kernel

private def box18788_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram0_left.bind (run row18788Orientation.signs 7 0x321098a481949154215343512130))).map Grid.toRows)
private def box18788_7_gram1_run0 : Option (Grid 12) := box18788_7_gram1_run0Rows.map Grid.ofRows
private theorem box18788_7_gram1_run0_eq : (box18788_7_gram0_left.bind (run row18788Orientation.signs 7 0x321098a481949154215343512130)) = box18788_7_gram1_run0 := by decide +kernel

private theorem box18788_7_gram1_run : box18788_7_gram0_left.bind (run row18788Orientation.signs 7 0x321098a481949154215343512130) = box18788_7_gram1_run0 :=
  box18788_7_gram1_run0_eq

private def box18788_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram1_run0 0 0 3 4 (141598079977883) false).map Grid.toRows)
private def box18788_7_gram1_left : Option (Grid 12) := box18788_7_gram1_leftRows.map Grid.ofRows
private theorem box18788_7_gram1_left_eq : splitChild? row18788Orientation.signs box18788_7_gram1_run0 0 0 3 4 (141598079977883) false = box18788_7_gram1_left := by decide +kernel

private def box18788_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram1_run0 0 0 3 4 (141598079977883) true).map Grid.toRows)
private def box18788_7_gram1_right : Option (Grid 12) := box18788_7_gram1_rightRows.map Grid.ofRows
private theorem box18788_7_gram1_right_eq : splitChild? row18788Orientation.signs box18788_7_gram1_run0 0 0 3 4 (141598079977883) true = box18788_7_gram1_right := by decide +kernel

private def box18788_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram1_left.bind (run row18788Orientation.signs 32 0x31606130618460846354546364538143653260323261213032104365819461846354915454632163645381436532613232104365819461849154546364532153814365325341))).map Grid.toRows)
private def box18788_7_gram2_run0 : Option (Grid 12) := box18788_7_gram2_run0Rows.map Grid.ofRows
private theorem box18788_7_gram2_run0_eq : (box18788_7_gram1_left.bind (run row18788Orientation.signs 32 0x31606130618460846354546364538143653260323261213032104365819461846354915454632163645381436532613232104365819461849154546364532153814365325341)) = box18788_7_gram2_run0 := by decide +kernel

private def box18788_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram2_run0.bind (run row18788Orientation.signs 3 0x316061306184))).map Grid.toRows)
private def box18788_7_gram2_run32 : Option (Grid 12) := box18788_7_gram2_run32Rows.map Grid.ofRows
private theorem box18788_7_gram2_run32_eq : (box18788_7_gram2_run0.bind (run row18788Orientation.signs 3 0x316061306184)) = box18788_7_gram2_run32 := by decide +kernel

private theorem box18788_7_gram2_run : box18788_7_gram1_left.bind (run row18788Orientation.signs 35 0x31606130618460846354546364538143653260323261213032104365819461846354915454632163645381436532613232104365819461849154546364532153814365325341) = box18788_7_gram2_run32 :=
  run_from_eq row18788Orientation.signs 32 3 0x31606130618460846354546364538143653260323261213032104365819461846354915454632163645381436532613232104365819461849154546364532153814365325341 box18788_7_gram2_run0_eq (box18788_7_gram2_run32_eq)

def box18788_7_gram2 : Tree 12 := .close 35 0x31606130618460846354546364538143653260323261213032104365819461846354915454632163645381436532613232104365819461849154546364532153814365325341
private theorem box18788_7_gram2_checked : box18788_7_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box18788_7_gram2_run (by decide +kernel)

private def box18788_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram1_right.bind (run row18788Orientation.signs 1 0x4031))).map Grid.toRows)
private def box18788_7_gram3_run0 : Option (Grid 12) := box18788_7_gram3_run0Rows.map Grid.ofRows
private theorem box18788_7_gram3_run0_eq : (box18788_7_gram1_right.bind (run row18788Orientation.signs 1 0x4031)) = box18788_7_gram3_run0 := by decide +kernel

private theorem box18788_7_gram3_run : box18788_7_gram1_right.bind (run row18788Orientation.signs 1 0x4031) = box18788_7_gram3_run0 :=
  box18788_7_gram3_run0_eq

private def box18788_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram3_run0 0 0 4 5 (70838004121503) false).map Grid.toRows)
private def box18788_7_gram3_left : Option (Grid 12) := box18788_7_gram3_leftRows.map Grid.ofRows
private theorem box18788_7_gram3_left_eq : splitChild? row18788Orientation.signs box18788_7_gram3_run0 0 0 4 5 (70838004121503) false = box18788_7_gram3_left := by decide +kernel

private def box18788_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram3_run0 0 0 4 5 (70838004121503) true).map Grid.toRows)
private def box18788_7_gram3_right : Option (Grid 12) := box18788_7_gram3_rightRows.map Grid.ofRows
private theorem box18788_7_gram3_right_eq : splitChild? row18788Orientation.signs box18788_7_gram3_run0 0 0 4 5 (70838004121503) true = box18788_7_gram3_right := by decide +kernel

private def box18788_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram3_left.bind (run row18788Orientation.signs 23 0x43212130321042862194423182903290984042869154829380939253549190519341984091549054645390515041))).map Grid.toRows)
private def box18788_7_gram4_run0 : Option (Grid 12) := box18788_7_gram4_run0Rows.map Grid.ofRows
private theorem box18788_7_gram4_run0_eq : (box18788_7_gram3_left.bind (run row18788Orientation.signs 23 0x43212130321042862194423182903290984042869154829380939253549190519341984091549054645390515041)) = box18788_7_gram4_run0 := by decide +kernel

private theorem box18788_7_gram4_run : box18788_7_gram3_left.bind (run row18788Orientation.signs 23 0x43212130321042862194423182903290984042869154829380939253549190519341984091549054645390515041) = box18788_7_gram4_run0 :=
  box18788_7_gram4_run0_eq

def box18788_7_gram4 : Tree 12 := .close 23 0x43212130321042862194423182903290984042869154829380939253549190519341984091549054645390515041
private theorem box18788_7_gram4_checked : box18788_7_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box18788_7_gram4_run (by decide +kernel)

private def box18788_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram3_right.bind (run row18788Orientation.signs 31 0x2130321042866184829321536132905164319321502198402130321061848163215361329051643150212130321061329341213032108194915421535341))).map Grid.toRows)
private def box18788_7_gram5_run0 : Option (Grid 12) := box18788_7_gram5_run0Rows.map Grid.ofRows
private theorem box18788_7_gram5_run0_eq : (box18788_7_gram3_right.bind (run row18788Orientation.signs 31 0x2130321042866184829321536132905164319321502198402130321061848163215361329051643150212130321061329341213032108194915421535341)) = box18788_7_gram5_run0 := by decide +kernel

private theorem box18788_7_gram5_run : box18788_7_gram3_right.bind (run row18788Orientation.signs 31 0x2130321042866184829321536132905164319321502198402130321061848163215361329051643150212130321061329341213032108194915421535341) = box18788_7_gram5_run0 :=
  box18788_7_gram5_run0_eq

private def box18788_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram5_run0 0 0 3 4 (174170725185929) false).map Grid.toRows)
private def box18788_7_gram5_left : Option (Grid 12) := box18788_7_gram5_leftRows.map Grid.ofRows
private theorem box18788_7_gram5_left_eq : splitChild? row18788Orientation.signs box18788_7_gram5_run0 0 0 3 4 (174170725185929) false = box18788_7_gram5_left := by decide +kernel

private def box18788_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram5_run0 0 0 3 4 (174170725185929) true).map Grid.toRows)
private def box18788_7_gram5_right : Option (Grid 12) := box18788_7_gram5_rightRows.map Grid.ofRows
private theorem box18788_7_gram5_right_eq : splitChild? row18788Orientation.signs box18788_7_gram5_run0 0 0 3 4 (174170725185929) true = box18788_7_gram5_right := by decide +kernel

private def box18788_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram5_left.bind (run row18788Orientation.signs 28 0x4063436263426032326164314231632121306320321042866184608482939253215381439342613293415341643142314031984021303210))).map Grid.toRows)
private def box18788_7_gram6_run0 : Option (Grid 12) := box18788_7_gram6_run0Rows.map Grid.ofRows
private theorem box18788_7_gram6_run0_eq : (box18788_7_gram5_left.bind (run row18788Orientation.signs 28 0x4063436263426032326164314231632121306320321042866184608482939253215381439342613293415341643142314031984021303210)) = box18788_7_gram6_run0 := by decide +kernel

private theorem box18788_7_gram6_run : box18788_7_gram5_left.bind (run row18788Orientation.signs 28 0x4063436263426032326164314231632121306320321042866184608482939253215381439342613293415341643142314031984021303210) = box18788_7_gram6_run0 :=
  box18788_7_gram6_run0_eq

def box18788_7_gram6 : Tree 12 := .close 28 0x4063436263426032326164314231632121306320321042866184608482939253215381439342613293415341643142314031984021303210
private theorem box18788_7_gram6_checked : box18788_7_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box18788_7_gram6_run (by decide +kernel)

private def box18788_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram5_right.bind (run row18788Orientation.signs 13 0x6184816361326321215021303210618421538143534150414031))).map Grid.toRows)
private def box18788_7_gram7_run0 : Option (Grid 12) := box18788_7_gram7_run0Rows.map Grid.ofRows
private theorem box18788_7_gram7_run0_eq : (box18788_7_gram5_right.bind (run row18788Orientation.signs 13 0x6184816361326321215021303210618421538143534150414031)) = box18788_7_gram7_run0 := by decide +kernel

private theorem box18788_7_gram7_run : box18788_7_gram5_right.bind (run row18788Orientation.signs 13 0x6184816361326321215021303210618421538143534150414031) = box18788_7_gram7_run0 :=
  box18788_7_gram7_run0_eq

def box18788_7_gram7 : Tree 12 := .close 13 0x6184816361326321215021303210618421538143534150414031
private theorem box18788_7_gram7_checked : box18788_7_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box18788_7_gram7_run (by decide +kernel)

def box18788_7_gram5 : Tree 12 := .split 31 0x2130321042866184829321536132905164319321502198402130321061848163215361329051643150212130321061329341213032108194915421535341 3 4 (174170725185929) box18788_7_gram6 box18788_7_gram7
private theorem box18788_7_gram5_checked : box18788_7_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box18788_7_gram5_run box18788_7_gram5_left_eq box18788_7_gram5_right_eq box18788_7_gram6_checked box18788_7_gram7_checked

def box18788_7_gram3 : Tree 12 := .split 1 0x4031 4 5 (70838004121503) box18788_7_gram4 box18788_7_gram5
private theorem box18788_7_gram3_checked : box18788_7_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box18788_7_gram3_run box18788_7_gram3_left_eq box18788_7_gram3_right_eq box18788_7_gram4_checked box18788_7_gram5_checked

def box18788_7_gram1 : Tree 12 := .split 7 0x321098a481949154215343512130 3 4 (141598079977883) box18788_7_gram2 box18788_7_gram3
private theorem box18788_7_gram1_checked : box18788_7_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_7_gram1_run box18788_7_gram1_left_eq box18788_7_gram1_right_eq box18788_7_gram2_checked box18788_7_gram3_checked

private def box18788_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram0_right.bind (run row18788Orientation.signs 16 0x6132502132102153915242312130321042532153213032104385215321304210))).map Grid.toRows)
private def box18788_7_gram8_run0 : Option (Grid 12) := box18788_7_gram8_run0Rows.map Grid.ofRows
private theorem box18788_7_gram8_run0_eq : (box18788_7_gram0_right.bind (run row18788Orientation.signs 16 0x6132502132102153915242312130321042532153213032104385215321304210)) = box18788_7_gram8_run0 := by decide +kernel

private theorem box18788_7_gram8_run : box18788_7_gram0_right.bind (run row18788Orientation.signs 16 0x6132502132102153915242312130321042532153213032104385215321304210) = box18788_7_gram8_run0 :=
  box18788_7_gram8_run0_eq

private def box18788_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram8_run0 0 0 3 4 (141398287270644) false).map Grid.toRows)
private def box18788_7_gram8_left : Option (Grid 12) := box18788_7_gram8_leftRows.map Grid.ofRows
private theorem box18788_7_gram8_left_eq : splitChild? row18788Orientation.signs box18788_7_gram8_run0 0 0 3 4 (141398287270644) false = box18788_7_gram8_left := by decide +kernel

private def box18788_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram8_run0 0 0 3 4 (141398287270644) true).map Grid.toRows)
private def box18788_7_gram8_right : Option (Grid 12) := box18788_7_gram8_rightRows.map Grid.ofRows
private theorem box18788_7_gram8_right_eq : splitChild? row18788Orientation.signs box18788_7_gram8_run0 0 0 3 4 (141398287270644) true = box18788_7_gram8_right := by decide +kernel

private def box18788_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram8_left.bind (run row18788Orientation.signs 4 0x5483985381439341))).map Grid.toRows)
private def box18788_7_gram9_run0 : Option (Grid 12) := box18788_7_gram9_run0Rows.map Grid.ofRows
private theorem box18788_7_gram9_run0_eq : (box18788_7_gram8_left.bind (run row18788Orientation.signs 4 0x5483985381439341)) = box18788_7_gram9_run0 := by decide +kernel

private theorem box18788_7_gram9_run : box18788_7_gram8_left.bind (run row18788Orientation.signs 4 0x5483985381439341) = box18788_7_gram9_run0 :=
  box18788_7_gram9_run0_eq

private def box18788_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram9_run0 0 0 4 5 (154614353861122) false).map Grid.toRows)
private def box18788_7_gram9_left : Option (Grid 12) := box18788_7_gram9_leftRows.map Grid.ofRows
private theorem box18788_7_gram9_left_eq : splitChild? row18788Orientation.signs box18788_7_gram9_run0 0 0 4 5 (154614353861122) false = box18788_7_gram9_left := by decide +kernel

private def box18788_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram9_run0 0 0 4 5 (154614353861122) true).map Grid.toRows)
private def box18788_7_gram9_right : Option (Grid 12) := box18788_7_gram9_rightRows.map Grid.ofRows
private theorem box18788_7_gram9_right_eq : splitChild? row18788Orientation.signs box18788_7_gram9_run0 0 0 4 5 (154614353861122) true = box18788_7_gram9_right := by decide +kernel

private def box18788_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram9_left.bind (run row18788Orientation.signs 6 0x618498409051915464534051))).map Grid.toRows)
private def box18788_7_gram10_run0 : Option (Grid 12) := box18788_7_gram10_run0Rows.map Grid.ofRows
private theorem box18788_7_gram10_run0_eq : (box18788_7_gram9_left.bind (run row18788Orientation.signs 6 0x618498409051915464534051)) = box18788_7_gram10_run0 := by decide +kernel

private theorem box18788_7_gram10_run : box18788_7_gram9_left.bind (run row18788Orientation.signs 6 0x618498409051915464534051) = box18788_7_gram10_run0 :=
  box18788_7_gram10_run0_eq

private def box18788_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram10_run0 0 0 3 4 (108725745708978) false).map Grid.toRows)
private def box18788_7_gram10_left : Option (Grid 12) := box18788_7_gram10_leftRows.map Grid.ofRows
private theorem box18788_7_gram10_left_eq : splitChild? row18788Orientation.signs box18788_7_gram10_run0 0 0 3 4 (108725745708978) false = box18788_7_gram10_left := by decide +kernel

private def box18788_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_7_gram10_run0 0 0 3 4 (108725745708978) true).map Grid.toRows)
private def box18788_7_gram10_right : Option (Grid 12) := box18788_7_gram10_rightRows.map Grid.ofRows
private theorem box18788_7_gram10_right_eq : splitChild? row18788Orientation.signs box18788_7_gram10_run0 0 0 3 4 (108725745708978) true = box18788_7_gram10_right := by decide +kernel

private def box18788_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram10_left.bind (run row18788Orientation.signs 32 0x21602130321061846084216364536532603253613261803121306320819591846184608464538143653261328541803140319840324081954385908591849054426364538543814353414031))).map Grid.toRows)
private def box18788_7_gram11_run0 : Option (Grid 12) := box18788_7_gram11_run0Rows.map Grid.ofRows
private theorem box18788_7_gram11_run0_eq : (box18788_7_gram10_left.bind (run row18788Orientation.signs 32 0x21602130321061846084216364536532603253613261803121306320819591846184608464538143653261328541803140319840324081954385908591849054426364538543814353414031)) = box18788_7_gram11_run0 := by decide +kernel

private def box18788_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram11_run0.bind (run row18788Orientation.signs 6 0x216021303210618460842163))).map Grid.toRows)
private def box18788_7_gram11_run32 : Option (Grid 12) := box18788_7_gram11_run32Rows.map Grid.ofRows
private theorem box18788_7_gram11_run32_eq : (box18788_7_gram11_run0.bind (run row18788Orientation.signs 6 0x216021303210618460842163)) = box18788_7_gram11_run32 := by decide +kernel

private theorem box18788_7_gram11_run : box18788_7_gram10_left.bind (run row18788Orientation.signs 38 0x21602130321061846084216364536532603253613261803121306320819591846184608464538143653261328541803140319840324081954385908591849054426364538543814353414031) = box18788_7_gram11_run32 :=
  run_from_eq row18788Orientation.signs 32 6 0x21602130321061846084216364536532603253613261803121306320819591846184608464538143653261328541803140319840324081954385908591849054426364538543814353414031 box18788_7_gram11_run0_eq (box18788_7_gram11_run32_eq)

def box18788_7_gram11 : Tree 12 := .close 38 0x21602130321061846084216364536532603253613261803121306320819591846184608464538143653261328541803140319840324081954385908591849054426364538543814353414031
private theorem box18788_7_gram11_checked : box18788_7_gram11.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box18788_7_gram11_run (by decide +kernel)

private def box18788_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram10_right.bind (run row18788Orientation.signs 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031))).map Grid.toRows)
private def box18788_7_gram12_run0 : Option (Grid 12) := box18788_7_gram12_run0Rows.map Grid.ofRows
private theorem box18788_7_gram12_run0_eq : (box18788_7_gram10_right.bind (run row18788Orientation.signs 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031)) = box18788_7_gram12_run0 := by decide +kernel

private theorem box18788_7_gram12_run : box18788_7_gram10_right.bind (run row18788Orientation.signs 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031) = box18788_7_gram12_run0 :=
  box18788_7_gram12_run0_eq

def box18788_7_gram12 : Tree 12 := .close 20 0x64323261423163214260213064203210618460844263425321538143603232515341643142314031
private theorem box18788_7_gram12_checked : box18788_7_gram12.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box18788_7_gram12_run (by decide +kernel)

def box18788_7_gram10 : Tree 12 := .split 6 0x618498409051915464534051 3 4 (108725745708978) box18788_7_gram11 box18788_7_gram12
private theorem box18788_7_gram10_checked : box18788_7_gram10.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box18788_7_gram10_run box18788_7_gram10_left_eq box18788_7_gram10_right_eq box18788_7_gram11_checked box18788_7_gram12_checked

private def box18788_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram9_right.bind (run row18788Orientation.signs 9 0x43212130321042a54385a254548321535341))).map Grid.toRows)
private def box18788_7_gram13_run0 : Option (Grid 12) := box18788_7_gram13_run0Rows.map Grid.ofRows
private theorem box18788_7_gram13_run0_eq : (box18788_7_gram9_right.bind (run row18788Orientation.signs 9 0x43212130321042a54385a254548321535341)) = box18788_7_gram13_run0 := by decide +kernel

private theorem box18788_7_gram13_run : box18788_7_gram9_right.bind (run row18788Orientation.signs 9 0x43212130321042a54385a254548321535341) = box18788_7_gram13_run0 :=
  box18788_7_gram13_run0_eq

def box18788_7_gram13 : Tree 12 := .close 9 0x43212130321042a54385a254548321535341
private theorem box18788_7_gram13_checked : box18788_7_gram13.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box18788_7_gram13_run (by decide +kernel)

def box18788_7_gram9 : Tree 12 := .split 4 0x5483985381439341 4 5 (154614353861122) box18788_7_gram10 box18788_7_gram13
private theorem box18788_7_gram9_checked : box18788_7_gram9.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box18788_7_gram9_run box18788_7_gram9_left_eq box18788_7_gram9_right_eq box18788_7_gram10_checked box18788_7_gram13_checked

private def box18788_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_7_gram8_right.bind (run row18788Orientation.signs 25 0x4321426064204310608442535342643260324051534164314231503121304310321042532153543240515341543242314031))).map Grid.toRows)
private def box18788_7_gram14_run0 : Option (Grid 12) := box18788_7_gram14_run0Rows.map Grid.ofRows
private theorem box18788_7_gram14_run0_eq : (box18788_7_gram8_right.bind (run row18788Orientation.signs 25 0x4321426064204310608442535342643260324051534164314231503121304310321042532153543240515341543242314031)) = box18788_7_gram14_run0 := by decide +kernel

private theorem box18788_7_gram14_run : box18788_7_gram8_right.bind (run row18788Orientation.signs 25 0x4321426064204310608442535342643260324051534164314231503121304310321042532153543240515341543242314031) = box18788_7_gram14_run0 :=
  box18788_7_gram14_run0_eq

def box18788_7_gram14 : Tree 12 := .close 25 0x4321426064204310608442535342643260324051534164314231503121304310321042532153543240515341543242314031
private theorem box18788_7_gram14_checked : box18788_7_gram14.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box18788_7_gram14_run (by decide +kernel)

def box18788_7_gram8 : Tree 12 := .split 16 0x6132502132102153915242312130321042532153213032104385215321304210 3 4 (141398287270644) box18788_7_gram9 box18788_7_gram14
private theorem box18788_7_gram8_checked : box18788_7_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_7_gram8_run box18788_7_gram8_left_eq box18788_7_gram8_right_eq box18788_7_gram9_checked box18788_7_gram14_checked

def box18788_7_gram0 : Tree 12 := .split 16 0x6152653232102153213032102153213032102153213032106153215321303210 4 5 (116139792878994) box18788_7_gram1 box18788_7_gram8
private theorem box18788_7_gram0_checked : box18788_7_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_7_start = true :=
  Tree.checkToFrom_split_eq box18788_7_gram0_run box18788_7_gram0_left_eq box18788_7_gram0_right_eq box18788_7_gram1_checked box18788_7_gram8_checked

def box18788_7 : CoherenceTree 12 := .box box18788_7_gram0

theorem box18788_7_checked : box18788_7.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box18788_7_gram0)
    box18788_7_start_eq box18788_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

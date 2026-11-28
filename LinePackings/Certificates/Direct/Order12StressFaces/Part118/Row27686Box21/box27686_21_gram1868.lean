module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1828_right.bind (run row27686Orientation.signs 13 0x2130321082736021213032102130321092402130a37132717531))).map Grid.toRows)
private def box27686_21_gram1868_run0 : Option (Grid 12) := box27686_21_gram1868_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1868_run0_eq : (box27686_21_gram1828_right.bind (run row27686Orientation.signs 13 0x2130321082736021213032102130321092402130a37132717531)) = box27686_21_gram1868_run0 := by decide +kernel

private theorem box27686_21_gram1868_run : box27686_21_gram1828_right.bind (run row27686Orientation.signs 13 0x2130321082736021213032102130321092402130a37132717531) = box27686_21_gram1868_run0 :=
  box27686_21_gram1868_run0_eq

private def box27686_21_gram1868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1868_run0 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram1868_left : Option (Grid 12) := box27686_21_gram1868_leftRows.map Grid.ofRows
private theorem box27686_21_gram1868_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1868_run0 0 0 1 10 (93538505663265) false = box27686_21_gram1868_left := by decide +kernel

private def box27686_21_gram1868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1868_run0 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram1868_right : Option (Grid 12) := box27686_21_gram1868_rightRows.map Grid.ofRows
private theorem box27686_21_gram1868_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1868_run0 0 0 1 10 (93538505663265) true = box27686_21_gram1868_right := by decide +kernel

private def box27686_21_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1868_left.bind (run row27686Orientation.signs 9 0x9174718387a1973191747183817387a19731))).map Grid.toRows)
private def box27686_21_gram1869_run0 : Option (Grid 12) := box27686_21_gram1869_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1869_run0_eq : (box27686_21_gram1868_left.bind (run row27686Orientation.signs 9 0x9174718387a1973191747183817387a19731)) = box27686_21_gram1869_run0 := by decide +kernel

private theorem box27686_21_gram1869_run : box27686_21_gram1868_left.bind (run row27686Orientation.signs 9 0x9174718387a1973191747183817387a19731) = box27686_21_gram1869_run0 :=
  box27686_21_gram1869_run0_eq

def box27686_21_gram1869 : Tree 12 := .close 9 0x9174718387a1973191747183817387a19731
private theorem box27686_21_gram1869_checked : box27686_21_gram1869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1868_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1869_run (by decide +kernel)

private def box27686_21_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1868_right.bind (run row27686Orientation.signs 17 0x765391439231439063209143904340314390904387a143a787a2a37282a1a471a271))).map Grid.toRows)
private def box27686_21_gram1870_run0 : Option (Grid 12) := box27686_21_gram1870_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1870_run0_eq : (box27686_21_gram1868_right.bind (run row27686Orientation.signs 17 0x765391439231439063209143904340314390904387a143a787a2a37282a1a471a271)) = box27686_21_gram1870_run0 := by decide +kernel

private theorem box27686_21_gram1870_run : box27686_21_gram1868_right.bind (run row27686Orientation.signs 17 0x765391439231439063209143904340314390904387a143a787a2a37282a1a471a271) = box27686_21_gram1870_run0 :=
  box27686_21_gram1870_run0_eq

private def box27686_21_gram1870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1870_run0 0 0 1 7 (-39435493881426) false).map Grid.toRows)
private def box27686_21_gram1870_left : Option (Grid 12) := box27686_21_gram1870_leftRows.map Grid.ofRows
private theorem box27686_21_gram1870_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1870_run0 0 0 1 7 (-39435493881426) false = box27686_21_gram1870_left := by decide +kernel

private def box27686_21_gram1870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1870_run0 0 0 1 7 (-39435493881426) true).map Grid.toRows)
private def box27686_21_gram1870_right : Option (Grid 12) := box27686_21_gram1870_rightRows.map Grid.ofRows
private theorem box27686_21_gram1870_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1870_run0 0 0 1 7 (-39435493881426) true = box27686_21_gram1870_right := by decide +kernel

private def box27686_21_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1870_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_21_gram1871_run0 : Option (Grid 12) := box27686_21_gram1871_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1871_run0_eq : (box27686_21_gram1870_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_21_gram1871_run0 := by decide +kernel

private theorem box27686_21_gram1871_run : box27686_21_gram1870_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_21_gram1871_run0 :=
  box27686_21_gram1871_run0_eq

def box27686_21_gram1871 : Tree 12 := .close 2 0x71a57531
private theorem box27686_21_gram1871_checked : box27686_21_gram1871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1870_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1871_run (by decide +kernel)

private def box27686_21_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1870_right.bind (run row27686Orientation.signs 23 0x86b996b898b69675987186719571762161757621213032a776929672615275a152a1a371a2719271527197419731))).map Grid.toRows)
private def box27686_21_gram1872_run0 : Option (Grid 12) := box27686_21_gram1872_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1872_run0_eq : (box27686_21_gram1870_right.bind (run row27686Orientation.signs 23 0x86b996b898b69675987186719571762161757621213032a776929672615275a152a1a371a2719271527197419731)) = box27686_21_gram1872_run0 := by decide +kernel

private theorem box27686_21_gram1872_run : box27686_21_gram1870_right.bind (run row27686Orientation.signs 23 0x86b996b898b69675987186719571762161757621213032a776929672615275a152a1a371a2719271527197419731) = box27686_21_gram1872_run0 :=
  box27686_21_gram1872_run0_eq

def box27686_21_gram1872 : Tree 12 := .close 23 0x86b996b898b69675987186719571762161757621213032a776929672615275a152a1a371a2719271527197419731
private theorem box27686_21_gram1872_checked : box27686_21_gram1872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1870_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1872_run (by decide +kernel)

def box27686_21_gram1870 : Tree 12 := .split 17 0x765391439231439063209143904340314390904387a143a787a2a37282a1a471a271 1 7 (-39435493881426) box27686_21_gram1871 box27686_21_gram1872
private theorem box27686_21_gram1870_checked : box27686_21_gram1870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1868_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1870_run box27686_21_gram1870_left_eq box27686_21_gram1870_right_eq box27686_21_gram1871_checked box27686_21_gram1872_checked

def box27686_21_gram1868 : Tree 12 := .split 13 0x2130321082736021213032102130321092402130a37132717531 1 10 (93538505663265) box27686_21_gram1869 box27686_21_gram1870
theorem box27686_21_gram1868_checked : box27686_21_gram1868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1828_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1868_run box27686_21_gram1868_left_eq box27686_21_gram1868_right_eq box27686_21_gram1869_checked box27686_21_gram1870_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

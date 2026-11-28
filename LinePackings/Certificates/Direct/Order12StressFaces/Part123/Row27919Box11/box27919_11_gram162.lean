module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

/-! # Gram checks for row 27919 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_11_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram0_right.bind (run row27919Orientation.signs 11 0x32102130321021303210213032102130327571839753))).map Grid.toRows)
private def box27919_11_gram162_run0 : Option (Grid 12) := box27919_11_gram162_run0Rows.map Grid.ofRows
private theorem box27919_11_gram162_run0_eq : (box27919_11_gram0_right.bind (run row27919Orientation.signs 11 0x32102130321021303210213032102130327571839753)) = box27919_11_gram162_run0 := by decide +kernel

private theorem box27919_11_gram162_run : box27919_11_gram0_right.bind (run row27919Orientation.signs 11 0x32102130321021303210213032102130327571839753) = box27919_11_gram162_run0 :=
  box27919_11_gram162_run0_eq

private def box27919_11_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram162_run0 0 0 1 7 (-72332751088084) false).map Grid.toRows)
private def box27919_11_gram162_left : Option (Grid 12) := box27919_11_gram162_leftRows.map Grid.ofRows
private theorem box27919_11_gram162_left_eq : splitChild? row27919Orientation.signs box27919_11_gram162_run0 0 0 1 7 (-72332751088084) false = box27919_11_gram162_left := by decide +kernel

private def box27919_11_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram162_run0 0 0 1 7 (-72332751088084) true).map Grid.toRows)
private def box27919_11_gram162_right : Option (Grid 12) := box27919_11_gram162_rightRows.map Grid.ofRows
private theorem box27919_11_gram162_right_eq : splitChild? row27919Orientation.signs box27919_11_gram162_run0 0 0 1 7 (-72332751088084) true = box27919_11_gram162_right := by decide +kernel

private def box27919_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram162_left.bind (run row27919Orientation.signs 4 0x3210217332717321))).map Grid.toRows)
private def box27919_11_gram163_run0 : Option (Grid 12) := box27919_11_gram163_run0Rows.map Grid.ofRows
private theorem box27919_11_gram163_run0_eq : (box27919_11_gram162_left.bind (run row27919Orientation.signs 4 0x3210217332717321)) = box27919_11_gram163_run0 := by decide +kernel

private theorem box27919_11_gram163_run : box27919_11_gram162_left.bind (run row27919Orientation.signs 4 0x3210217332717321) = box27919_11_gram163_run0 :=
  box27919_11_gram163_run0_eq

def box27919_11_gram163 : Tree 12 := .close 4 0x3210217332717321
private theorem box27919_11_gram163_checked : box27919_11_gram163.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram162_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram163_run (by decide +kernel)

private def box27919_11_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram162_right.bind (run row27919Orientation.signs 26 0x83977395978398739573975373212130321053977154978354713271732121309875715497839853547132718541732171545471))).map Grid.toRows)
private def box27919_11_gram164_run0 : Option (Grid 12) := box27919_11_gram164_run0Rows.map Grid.ofRows
private theorem box27919_11_gram164_run0_eq : (box27919_11_gram162_right.bind (run row27919Orientation.signs 26 0x83977395978398739573975373212130321053977154978354713271732121309875715497839853547132718541732171545471)) = box27919_11_gram164_run0 := by decide +kernel

private theorem box27919_11_gram164_run : box27919_11_gram162_right.bind (run row27919Orientation.signs 26 0x83977395978398739573975373212130321053977154978354713271732121309875715497839853547132718541732171545471) = box27919_11_gram164_run0 :=
  box27919_11_gram164_run0_eq

def box27919_11_gram164 : Tree 12 := .close 26 0x83977395978398739573975373212130321053977154978354713271732121309875715497839853547132718541732171545471
private theorem box27919_11_gram164_checked : box27919_11_gram164.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram162_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram164_run (by decide +kernel)

def box27919_11_gram162 : Tree 12 := .split 11 0x32102130321021303210213032102130327571839753 1 7 (-72332751088084) box27919_11_gram163 box27919_11_gram164
theorem box27919_11_gram162_checked : box27919_11_gram162.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram162_run box27919_11_gram162_left_eq box27919_11_gram162_right_eq box27919_11_gram163_checked box27919_11_gram164_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

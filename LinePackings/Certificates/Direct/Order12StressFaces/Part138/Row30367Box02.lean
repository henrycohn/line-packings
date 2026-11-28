module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30367 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30367_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30367Pattern row30367Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30367_2_start : Option (Grid 12) := box30367_2_startRows.map Grid.ofRows
private theorem box30367_2_start_eq : (some (angleStart row30367Pattern row30367Cuts (204526754952379, 204896190859312))) = box30367_2_start := by decide +kernel

private def box30367_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_2_start.bind (run row30367Orientation.signs 8 0x408275a982b5b2a585baba9743866384))).map Grid.toRows)
private def box30367_2_gram0_run0 : Option (Grid 12) := box30367_2_gram0_run0Rows.map Grid.ofRows
private theorem box30367_2_gram0_run0_eq : (box30367_2_start.bind (run row30367Orientation.signs 8 0x408275a982b5b2a585baba9743866384)) = box30367_2_gram0_run0 := by decide +kernel

private theorem box30367_2_gram0_run : box30367_2_start.bind (run row30367Orientation.signs 8 0x408275a982b5b2a585baba9743866384) = box30367_2_gram0_run0 :=
  box30367_2_gram0_run0_eq

private def box30367_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_2_gram0_run0 0 0 4 5 (112690954108126) false).map Grid.toRows)
private def box30367_2_gram0_left : Option (Grid 12) := box30367_2_gram0_leftRows.map Grid.ofRows
private theorem box30367_2_gram0_left_eq : splitChild? row30367Orientation.signs box30367_2_gram0_run0 0 0 4 5 (112690954108126) false = box30367_2_gram0_left := by decide +kernel

private def box30367_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_2_gram0_run0 0 0 4 5 (112690954108126) true).map Grid.toRows)
private def box30367_2_gram0_right : Option (Grid 12) := box30367_2_gram0_rightRows.map Grid.ofRows
private theorem box30367_2_gram0_right_eq : splitChild? row30367Orientation.signs box30367_2_gram0_run0 0 0 4 5 (112690954108126) true = box30367_2_gram0_right := by decide +kernel

private def box30367_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_2_gram0_left.bind (run row30367Orientation.signs 3 0x608181a5a154))).map Grid.toRows)
private def box30367_2_gram1_run0 : Option (Grid 12) := box30367_2_gram1_run0Rows.map Grid.ofRows
private theorem box30367_2_gram1_run0_eq : (box30367_2_gram0_left.bind (run row30367Orientation.signs 3 0x608181a5a154)) = box30367_2_gram1_run0 := by decide +kernel

private theorem box30367_2_gram1_run : box30367_2_gram0_left.bind (run row30367Orientation.signs 3 0x608181a5a154) = box30367_2_gram1_run0 :=
  box30367_2_gram1_run0_eq

private def box30367_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_2_gram1_run0 0 0 5 6 (112690954108126) false).map Grid.toRows)
private def box30367_2_gram1_left : Option (Grid 12) := box30367_2_gram1_leftRows.map Grid.ofRows
private theorem box30367_2_gram1_left_eq : splitChild? row30367Orientation.signs box30367_2_gram1_run0 0 0 5 6 (112690954108126) false = box30367_2_gram1_left := by decide +kernel

private def box30367_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_2_gram1_run0 0 0 5 6 (112690954108126) true).map Grid.toRows)
private def box30367_2_gram1_right : Option (Grid 12) := box30367_2_gram1_rightRows.map Grid.ofRows
private theorem box30367_2_gram1_right_eq : splitChild? row30367Orientation.signs box30367_2_gram1_run0 0 0 5 6 (112690954108126) true = box30367_2_gram1_right := by decide +kernel

private def box30367_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_2_gram1_left.bind (run row30367Orientation.signs 2 0x82b5b265))).map Grid.toRows)
private def box30367_2_gram2_run0 : Option (Grid 12) := box30367_2_gram2_run0Rows.map Grid.ofRows
private theorem box30367_2_gram2_run0_eq : (box30367_2_gram1_left.bind (run row30367Orientation.signs 2 0x82b5b265)) = box30367_2_gram2_run0 := by decide +kernel

private theorem box30367_2_gram2_run : box30367_2_gram1_left.bind (run row30367Orientation.signs 2 0x82b5b265) = box30367_2_gram2_run0 :=
  box30367_2_gram2_run0_eq

private def box30367_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_2_gram2_run0 0 0 4 5 (66588335732533) false).map Grid.toRows)
private def box30367_2_gram2_left : Option (Grid 12) := box30367_2_gram2_leftRows.map Grid.ofRows
private theorem box30367_2_gram2_left_eq : splitChild? row30367Orientation.signs box30367_2_gram2_run0 0 0 4 5 (66588335732533) false = box30367_2_gram2_left := by decide +kernel

private def box30367_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_2_gram2_run0 0 0 4 5 (66588335732533) true).map Grid.toRows)
private def box30367_2_gram2_right : Option (Grid 12) := box30367_2_gram2_rightRows.map Grid.ofRows
private theorem box30367_2_gram2_right_eq : splitChild? row30367Orientation.signs box30367_2_gram2_run0 0 0 4 5 (66588335732533) true = box30367_2_gram2_right := by decide +kernel

private def box30367_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_2_gram2_left.bind (run row30367Orientation.signs 9 0x81424281824121808120821021a48254a154))).map Grid.toRows)
private def box30367_2_gram3_run0 : Option (Grid 12) := box30367_2_gram3_run0Rows.map Grid.ofRows
private theorem box30367_2_gram3_run0_eq : (box30367_2_gram2_left.bind (run row30367Orientation.signs 9 0x81424281824121808120821021a48254a154)) = box30367_2_gram3_run0 := by decide +kernel

private theorem box30367_2_gram3_run : box30367_2_gram2_left.bind (run row30367Orientation.signs 9 0x81424281824121808120821021a48254a154) = box30367_2_gram3_run0 :=
  box30367_2_gram3_run0_eq

def box30367_2_gram3 : Tree 12 := .close 9 0x81424281824121808120821021a48254a154
private theorem box30367_2_gram3_checked : box30367_2_gram3.checkToFrom row30367Orientation.signs (fun _ => false) box30367_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box30367_2_gram3_run (by decide +kernel)

private def box30367_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_2_gram2_right.bind (run row30367Orientation.signs 32 0x421042b640b6b0a32183ba53b3a2a3823182a0826082a0428042b4328132a3b1b481b381b281428132814081a05153415041b480218081603160824032403120431053a842862186408682b581a5b395a375618460845084a1826082b052a342428132814081b3618541534150412180816031608240324053a8428682b581a5a375618460845084608240818541534132608160316082403140408660846082408182408120218440814051812081a521a4a1545042))).map Grid.toRows)
private def box30367_2_gram4_run0 : Option (Grid 12) := box30367_2_gram4_run0Rows.map Grid.ofRows
private theorem box30367_2_gram4_run0_eq : (box30367_2_gram2_right.bind (run row30367Orientation.signs 32 0x421042b640b6b0a32183ba53b3a2a3823182a0826082a0428042b4328132a3b1b481b381b281428132814081a05153415041b480218081603160824032403120431053a842862186408682b581a5b395a375618460845084a1826082b052a342428132814081b3618541534150412180816031608240324053a8428682b581a5a375618460845084608240818541534132608160316082403140408660846082408182408120218440814051812081a521a4a1545042)) = box30367_2_gram4_run0 := by decide +kernel

private def box30367_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_2_gram4_run0.bind (run row30367Orientation.signs 32 0x421042b640b6b0a32183ba53b3a2a3823182a0826082a0428042b4328132a3b1b481b381b281428132814081a05153415041b480218081603160824032403120431053a842862186408682b581a5b395a375618460845084a1826082b052a342428132814081b3618541534150412180816031608240))).map Grid.toRows)
private def box30367_2_gram4_run32 : Option (Grid 12) := box30367_2_gram4_run32Rows.map Grid.ofRows
private theorem box30367_2_gram4_run32_eq : (box30367_2_gram4_run0.bind (run row30367Orientation.signs 32 0x421042b640b6b0a32183ba53b3a2a3823182a0826082a0428042b4328132a3b1b481b381b281428132814081a05153415041b480218081603160824032403120431053a842862186408682b581a5b395a375618460845084a1826082b052a342428132814081b3618541534150412180816031608240)) = box30367_2_gram4_run32 := by decide +kernel

private def box30367_2_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_2_gram4_run32.bind (run row30367Orientation.signs 27 0x421042b640b6b0a32183ba53b3a2a3823182a0826082a0428042b4328132a3b1b481b381b281428132814081a05153415041b4802180))).map Grid.toRows)
private def box30367_2_gram4_run64 : Option (Grid 12) := box30367_2_gram4_run64Rows.map Grid.ofRows
private theorem box30367_2_gram4_run64_eq : (box30367_2_gram4_run32.bind (run row30367Orientation.signs 27 0x421042b640b6b0a32183ba53b3a2a3823182a0826082a0428042b4328132a3b1b481b381b281428132814081a05153415041b4802180)) = box30367_2_gram4_run64 := by decide +kernel

private theorem box30367_2_gram4_run : box30367_2_gram2_right.bind (run row30367Orientation.signs 91 0x421042b640b6b0a32183ba53b3a2a3823182a0826082a0428042b4328132a3b1b481b381b281428132814081a05153415041b480218081603160824032403120431053a842862186408682b581a5b395a375618460845084a1826082b052a342428132814081b3618541534150412180816031608240324053a8428682b581a5a375618460845084608240818541534132608160316082403140408660846082408182408120218440814051812081a521a4a1545042) = box30367_2_gram4_run64 :=
  run_from_eq row30367Orientation.signs 32 59 0x421042b640b6b0a32183ba53b3a2a3823182a0826082a0428042b4328132a3b1b481b381b281428132814081a05153415041b480218081603160824032403120431053a842862186408682b581a5b395a375618460845084a1826082b052a342428132814081b3618541534150412180816031608240324053a8428682b581a5a375618460845084608240818541534132608160316082403140408660846082408182408120218440814051812081a521a4a1545042 box30367_2_gram4_run0_eq (run_from_eq row30367Orientation.signs 32 27 0x421042b640b6b0a32183ba53b3a2a3823182a0826082a0428042b4328132a3b1b481b381b281428132814081a05153415041b480218081603160824032403120431053a842862186408682b581a5b395a375618460845084a1826082b052a342428132814081b3618541534150412180816031608240 box30367_2_gram4_run32_eq (box30367_2_gram4_run64_eq))

def box30367_2_gram4 : Tree 12 := .close 91 0x421042b640b6b0a32183ba53b3a2a3823182a0826082a0428042b4328132a3b1b481b381b281428132814081a05153415041b480218081603160824032403120431053a842862186408682b581a5b395a375618460845084a1826082b052a342428132814081b3618541534150412180816031608240324053a8428682b581a5a375618460845084608240818541534132608160316082403140408660846082408182408120218440814051812081a521a4a1545042
private theorem box30367_2_gram4_checked : box30367_2_gram4.checkToFrom row30367Orientation.signs (fun _ => false) box30367_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box30367_2_gram4_run (by decide +kernel)

def box30367_2_gram2 : Tree 12 := .split 2 0x82b5b265 4 5 (66588335732533) box30367_2_gram3 box30367_2_gram4
private theorem box30367_2_gram2_checked : box30367_2_gram2.checkToFrom row30367Orientation.signs (fun _ => false) box30367_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box30367_2_gram2_run box30367_2_gram2_left_eq box30367_2_gram2_right_eq box30367_2_gram3_checked box30367_2_gram4_checked

private def box30367_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_2_gram1_right.bind (run row30367Orientation.signs 24 0x652050b660b55084b0435062b0526052b481b38160814081b361b061618081603160651031b740867165506260525061))).map Grid.toRows)
private def box30367_2_gram5_run0 : Option (Grid 12) := box30367_2_gram5_run0Rows.map Grid.ofRows
private theorem box30367_2_gram5_run0_eq : (box30367_2_gram1_right.bind (run row30367Orientation.signs 24 0x652050b660b55084b0435062b0526052b481b38160814081b361b061618081603160651031b740867165506260525061)) = box30367_2_gram5_run0 := by decide +kernel

private theorem box30367_2_gram5_run : box30367_2_gram1_right.bind (run row30367Orientation.signs 24 0x652050b660b55084b0435062b0526052b481b38160814081b361b061618081603160651031b740867165506260525061) = box30367_2_gram5_run0 :=
  box30367_2_gram5_run0_eq

def box30367_2_gram5 : Tree 12 := .close 24 0x652050b660b55084b0435062b0526052b481b38160814081b361b061618081603160651031b740867165506260525061
private theorem box30367_2_gram5_checked : box30367_2_gram5.checkToFrom row30367Orientation.signs (fun _ => false) box30367_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box30367_2_gram5_run (by decide +kernel)

def box30367_2_gram1 : Tree 12 := .split 3 0x608181a5a154 5 6 (112690954108126) box30367_2_gram2 box30367_2_gram5
private theorem box30367_2_gram1_checked : box30367_2_gram1.checkToFrom row30367Orientation.signs (fun _ => false) box30367_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30367_2_gram1_run box30367_2_gram1_left_eq box30367_2_gram1_right_eq box30367_2_gram2_checked box30367_2_gram5_checked

private def box30367_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_2_gram0_right.bind (run row30367Orientation.signs 32 0x40a550a4a063a682a382a342a042a0514051504132608240324054204286408660846082504240515041824032a9a386408254b14051b49782b57465b25492545042))).map Grid.toRows)
private def box30367_2_gram6_run0 : Option (Grid 12) := box30367_2_gram6_run0Rows.map Grid.ofRows
private theorem box30367_2_gram6_run0_eq : (box30367_2_gram0_right.bind (run row30367Orientation.signs 32 0x40a550a4a063a682a382a342a042a0514051504132608240324054204286408660846082504240515041824032a9a386408254b14051b49782b57465b25492545042)) = box30367_2_gram6_run0 := by decide +kernel

private def box30367_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_2_gram6_run0.bind (run row30367Orientation.signs 1 0x40a5))).map Grid.toRows)
private def box30367_2_gram6_run32 : Option (Grid 12) := box30367_2_gram6_run32Rows.map Grid.ofRows
private theorem box30367_2_gram6_run32_eq : (box30367_2_gram6_run0.bind (run row30367Orientation.signs 1 0x40a5)) = box30367_2_gram6_run32 := by decide +kernel

private theorem box30367_2_gram6_run : box30367_2_gram0_right.bind (run row30367Orientation.signs 33 0x40a550a4a063a682a382a342a042a0514051504132608240324054204286408660846082504240515041824032a9a386408254b14051b49782b57465b25492545042) = box30367_2_gram6_run32 :=
  run_from_eq row30367Orientation.signs 32 1 0x40a550a4a063a682a382a342a042a0514051504132608240324054204286408660846082504240515041824032a9a386408254b14051b49782b57465b25492545042 box30367_2_gram6_run0_eq (box30367_2_gram6_run32_eq)

def box30367_2_gram6 : Tree 12 := .close 33 0x40a550a4a063a682a382a342a042a0514051504132608240324054204286408660846082504240515041824032a9a386408254b14051b49782b57465b25492545042
private theorem box30367_2_gram6_checked : box30367_2_gram6.checkToFrom row30367Orientation.signs (fun _ => false) box30367_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box30367_2_gram6_run (by decide +kernel)

def box30367_2_gram0 : Tree 12 := .split 8 0x408275a982b5b2a585baba9743866384 4 5 (112690954108126) box30367_2_gram1 box30367_2_gram6
private theorem box30367_2_gram0_checked : box30367_2_gram0.checkToFrom row30367Orientation.signs (fun _ => false) box30367_2_start = true :=
  Tree.checkToFrom_split_eq box30367_2_gram0_run box30367_2_gram0_left_eq box30367_2_gram0_right_eq box30367_2_gram1_checked box30367_2_gram6_checked

def box30367_2 : CoherenceTree 12 := .box box30367_2_gram0

theorem box30367_2_checked : box30367_2.withAngles row30367Pattern row30367Orientation.signs row30367Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30367Pattern) (s := row30367Orientation.signs) (cuts := row30367Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30367_2_gram0)
    box30367_2_start_eq box30367_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

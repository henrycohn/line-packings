module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram90_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_11_gram91_run0 : Option (Grid 12) := box27686_11_gram91_run0Rows.map Grid.ofRows
private theorem box27686_11_gram91_run0_eq : (box27686_11_gram90_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_11_gram91_run0 := by decide +kernel

private theorem box27686_11_gram91_run : box27686_11_gram90_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_11_gram91_run0 :=
  box27686_11_gram91_run0_eq

private def box27686_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram91_run0 0 0 1 7 (-159384271114962) false).map Grid.toRows)
private def box27686_11_gram91_left : Option (Grid 12) := box27686_11_gram91_leftRows.map Grid.ofRows
private theorem box27686_11_gram91_left_eq : splitChild? row27686Orientation.signs box27686_11_gram91_run0 0 0 1 7 (-159384271114962) false = box27686_11_gram91_left := by decide +kernel

private def box27686_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram91_run0 0 0 1 7 (-159384271114962) true).map Grid.toRows)
private def box27686_11_gram91_right : Option (Grid 12) := box27686_11_gram91_rightRows.map Grid.ofRows
private theorem box27686_11_gram91_right_eq : splitChild? row27686Orientation.signs box27686_11_gram91_run0 0 0 1 7 (-159384271114962) true = box27686_11_gram91_right := by decide +kernel

private def box27686_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram91_left.bind (run row27686Orientation.signs 9 0x9740a97495749174a4715471974175417031))).map Grid.toRows)
private def box27686_11_gram92_run0 : Option (Grid 12) := box27686_11_gram92_run0Rows.map Grid.ofRows
private theorem box27686_11_gram92_run0_eq : (box27686_11_gram91_left.bind (run row27686Orientation.signs 9 0x9740a97495749174a4715471974175417031)) = box27686_11_gram92_run0 := by decide +kernel

private theorem box27686_11_gram92_run : box27686_11_gram91_left.bind (run row27686Orientation.signs 9 0x9740a97495749174a4715471974175417031) = box27686_11_gram92_run0 :=
  box27686_11_gram92_run0_eq

private def box27686_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram92_run0 0 0 1 10 (159384271114961) false).map Grid.toRows)
private def box27686_11_gram92_left : Option (Grid 12) := box27686_11_gram92_leftRows.map Grid.ofRows
private theorem box27686_11_gram92_left_eq : splitChild? row27686Orientation.signs box27686_11_gram92_run0 0 0 1 10 (159384271114961) false = box27686_11_gram92_left := by decide +kernel

private def box27686_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram92_run0 0 0 1 10 (159384271114961) true).map Grid.toRows)
private def box27686_11_gram92_right : Option (Grid 12) := box27686_11_gram92_rightRows.map Grid.ofRows
private theorem box27686_11_gram92_right_eq : splitChild? row27686Orientation.signs box27686_11_gram92_run0 0 0 1 10 (159384271114961) true = box27686_11_gram92_right := by decide +kernel

private def box27686_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram92_left.bind (run row27686Orientation.signs 1 0x4351))).map Grid.toRows)
private def box27686_11_gram93_run0 : Option (Grid 12) := box27686_11_gram93_run0Rows.map Grid.ofRows
private theorem box27686_11_gram93_run0_eq : (box27686_11_gram92_left.bind (run row27686Orientation.signs 1 0x4351)) = box27686_11_gram93_run0 := by decide +kernel

private theorem box27686_11_gram93_run : box27686_11_gram92_left.bind (run row27686Orientation.signs 1 0x4351) = box27686_11_gram93_run0 :=
  box27686_11_gram93_run0_eq

private def box27686_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram93_run0 0 0 3 7 (-58167268498299) false).map Grid.toRows)
private def box27686_11_gram93_left : Option (Grid 12) := box27686_11_gram93_leftRows.map Grid.ofRows
private theorem box27686_11_gram93_left_eq : splitChild? row27686Orientation.signs box27686_11_gram93_run0 0 0 3 7 (-58167268498299) false = box27686_11_gram93_left := by decide +kernel

private def box27686_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram93_run0 0 0 3 7 (-58167268498299) true).map Grid.toRows)
private def box27686_11_gram93_right : Option (Grid 12) := box27686_11_gram93_rightRows.map Grid.ofRows
private theorem box27686_11_gram93_right_eq : splitChild? row27686Orientation.signs box27686_11_gram93_run0 0 0 3 7 (-58167268498299) true = box27686_11_gram93_right := by decide +kernel

private def box27686_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram93_left.bind (run row27686Orientation.signs 32 0x73a887939870974087a380a3407380917341a04190317031a470a370914071309173a073907340737341a04198317031a47097407130a0739073407373417031403171304371734171307341a0417031713073417031713043919173a47170317130))).map Grid.toRows)
private def box27686_11_gram94_run0 : Option (Grid 12) := box27686_11_gram94_run0Rows.map Grid.ofRows
private theorem box27686_11_gram94_run0_eq : (box27686_11_gram93_left.bind (run row27686Orientation.signs 32 0x73a887939870974087a380a3407380917341a04190317031a470a370914071309173a073907340737341a04198317031a47097407130a0739073407373417031403171304371734171307341a0417031713073417031713043919173a47170317130)) = box27686_11_gram94_run0 := by decide +kernel

private def box27686_11_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram94_run0.bind (run row27686Orientation.signs 17 0x73a887939870974087a380a3407380917341a04190317031a470a370914071309173))).map Grid.toRows)
private def box27686_11_gram94_run32 : Option (Grid 12) := box27686_11_gram94_run32Rows.map Grid.ofRows
private theorem box27686_11_gram94_run32_eq : (box27686_11_gram94_run0.bind (run row27686Orientation.signs 17 0x73a887939870974087a380a3407380917341a04190317031a470a370914071309173)) = box27686_11_gram94_run32 := by decide +kernel

private theorem box27686_11_gram94_run : box27686_11_gram93_left.bind (run row27686Orientation.signs 49 0x73a887939870974087a380a3407380917341a04190317031a470a370914071309173a073907340737341a04198317031a47097407130a0739073407373417031403171304371734171307341a0417031713073417031713043919173a47170317130) = box27686_11_gram94_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x73a887939870974087a380a3407380917341a04190317031a470a370914071309173a073907340737341a04198317031a47097407130a0739073407373417031403171304371734171307341a0417031713073417031713043919173a47170317130 box27686_11_gram94_run0_eq (box27686_11_gram94_run32_eq)

def box27686_11_gram94 : Tree 12 := .close 49 0x73a887939870974087a380a3407380917341a04190317031a470a370914071309173a073907340737341a04198317031a47097407130a0739073407373417031403171304371734171307341a0417031713073417031713043919173a47170317130
private theorem box27686_11_gram94_checked : box27686_11_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram93_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram94_run (by decide +kernel)

private def box27686_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram93_right.bind (run row27686Orientation.signs 15 0x4031974090738091a4714371703140319173437097407130907370317130))).map Grid.toRows)
private def box27686_11_gram95_run0 : Option (Grid 12) := box27686_11_gram95_run0Rows.map Grid.ofRows
private theorem box27686_11_gram95_run0_eq : (box27686_11_gram93_right.bind (run row27686Orientation.signs 15 0x4031974090738091a4714371703140319173437097407130907370317130)) = box27686_11_gram95_run0 := by decide +kernel

private theorem box27686_11_gram95_run : box27686_11_gram93_right.bind (run row27686Orientation.signs 15 0x4031974090738091a4714371703140319173437097407130907370317130) = box27686_11_gram95_run0 :=
  box27686_11_gram95_run0_eq

private def box27686_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram95_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram95_left : Option (Grid 12) := box27686_11_gram95_leftRows.map Grid.ofRows
private theorem box27686_11_gram95_left_eq : splitChild? row27686Orientation.signs box27686_11_gram95_run0 0 0 1 10 (136074157382387) false = box27686_11_gram95_left := by decide +kernel

private def box27686_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram95_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram95_right : Option (Grid 12) := box27686_11_gram95_rightRows.map Grid.ofRows
private theorem box27686_11_gram95_right_eq : splitChild? row27686Orientation.signs box27686_11_gram95_run0 0 0 1 10 (136074157382387) true = box27686_11_gram95_right := by decide +kernel

private def box27686_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram95_left.bind (run row27686Orientation.signs 3 0xa341a041a471))).map Grid.toRows)
private def box27686_11_gram96_run0 : Option (Grid 12) := box27686_11_gram96_run0Rows.map Grid.ofRows
private theorem box27686_11_gram96_run0_eq : (box27686_11_gram95_left.bind (run row27686Orientation.signs 3 0xa341a041a471)) = box27686_11_gram96_run0 := by decide +kernel

private theorem box27686_11_gram96_run : box27686_11_gram95_left.bind (run row27686Orientation.signs 3 0xa341a041a471) = box27686_11_gram96_run0 :=
  box27686_11_gram96_run0_eq

private def box27686_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram96_run0 0 0 1 7 (-179187541608955) false).map Grid.toRows)
private def box27686_11_gram96_left : Option (Grid 12) := box27686_11_gram96_leftRows.map Grid.ofRows
private theorem box27686_11_gram96_left_eq : splitChild? row27686Orientation.signs box27686_11_gram96_run0 0 0 1 7 (-179187541608955) false = box27686_11_gram96_left := by decide +kernel

private def box27686_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram96_run0 0 0 1 7 (-179187541608955) true).map Grid.toRows)
private def box27686_11_gram96_right : Option (Grid 12) := box27686_11_gram96_rightRows.map Grid.ofRows
private theorem box27686_11_gram96_right_eq : splitChild? row27686Orientation.signs box27686_11_gram96_run0 0 0 1 7 (-179187541608955) true = box27686_11_gram96_right := by decide +kernel

private def box27686_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram96_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_11_gram97_run0 : Option (Grid 12) := box27686_11_gram97_run0Rows.map Grid.ofRows
private theorem box27686_11_gram97_run0_eq : (box27686_11_gram96_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_11_gram97_run0 := by decide +kernel

private theorem box27686_11_gram97_run : box27686_11_gram96_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_11_gram97_run0 :=
  box27686_11_gram97_run0_eq

def box27686_11_gram97 : Tree 12 := .close 1 0x7210
private theorem box27686_11_gram97_checked : box27686_11_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram96_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram97_run (by decide +kernel)

private def box27686_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram96_right.bind (run row27686Orientation.signs 18 0xa097a094a983a08390738091a341a0419870974087a380a39173a471a371437173417031))).map Grid.toRows)
private def box27686_11_gram98_run0 : Option (Grid 12) := box27686_11_gram98_run0Rows.map Grid.ofRows
private theorem box27686_11_gram98_run0_eq : (box27686_11_gram96_right.bind (run row27686Orientation.signs 18 0xa097a094a983a08390738091a341a0419870974087a380a39173a471a371437173417031)) = box27686_11_gram98_run0 := by decide +kernel

private theorem box27686_11_gram98_run : box27686_11_gram96_right.bind (run row27686Orientation.signs 18 0xa097a094a983a08390738091a341a0419870974087a380a39173a471a371437173417031) = box27686_11_gram98_run0 :=
  box27686_11_gram98_run0_eq

def box27686_11_gram98 : Tree 12 := .close 18 0xa097a094a983a08390738091a341a0419870974087a380a39173a471a371437173417031
private theorem box27686_11_gram98_checked : box27686_11_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram96_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram98_run (by decide +kernel)

def box27686_11_gram96 : Tree 12 := .split 3 0xa341a041a471 1 7 (-179187541608955) box27686_11_gram97 box27686_11_gram98
private theorem box27686_11_gram96_checked : box27686_11_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram95_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram96_run box27686_11_gram96_left_eq box27686_11_gram96_right_eq box27686_11_gram97_checked box27686_11_gram98_checked

private def box27686_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram95_right.bind (run row27686Orientation.signs 22 0x73a88793974073a88793907370319740713073a88793907370319870713073a88793987087a380a3a351a041))).map Grid.toRows)
private def box27686_11_gram99_run0 : Option (Grid 12) := box27686_11_gram99_run0Rows.map Grid.ofRows
private theorem box27686_11_gram99_run0_eq : (box27686_11_gram95_right.bind (run row27686Orientation.signs 22 0x73a88793974073a88793907370319740713073a88793907370319870713073a88793987087a380a3a351a041)) = box27686_11_gram99_run0 := by decide +kernel

private theorem box27686_11_gram99_run : box27686_11_gram95_right.bind (run row27686Orientation.signs 22 0x73a88793974073a88793907370319740713073a88793907370319870713073a88793987087a380a3a351a041) = box27686_11_gram99_run0 :=
  box27686_11_gram99_run0_eq

def box27686_11_gram99 : Tree 12 := .close 22 0x73a88793974073a88793907370319740713073a88793907370319870713073a88793987087a380a3a351a041
private theorem box27686_11_gram99_checked : box27686_11_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram95_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram99_run (by decide +kernel)

def box27686_11_gram95 : Tree 12 := .split 15 0x4031974090738091a4714371703140319173437097407130907370317130 1 10 (136074157382387) box27686_11_gram96 box27686_11_gram99
private theorem box27686_11_gram95_checked : box27686_11_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram93_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram95_run box27686_11_gram95_left_eq box27686_11_gram95_right_eq box27686_11_gram96_checked box27686_11_gram99_checked

def box27686_11_gram93 : Tree 12 := .split 1 0x4351 3 7 (-58167268498299) box27686_11_gram94 box27686_11_gram95
private theorem box27686_11_gram93_checked : box27686_11_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram92_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram93_run box27686_11_gram93_left_eq box27686_11_gram93_right_eq box27686_11_gram94_checked box27686_11_gram95_checked

private def box27686_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram92_right.bind (run row27686Orientation.signs 4 0x437575a1a451a351))).map Grid.toRows)
private def box27686_11_gram100_run0 : Option (Grid 12) := box27686_11_gram100_run0Rows.map Grid.ofRows
private theorem box27686_11_gram100_run0_eq : (box27686_11_gram92_right.bind (run row27686Orientation.signs 4 0x437575a1a451a351)) = box27686_11_gram100_run0 := by decide +kernel

private theorem box27686_11_gram100_run : box27686_11_gram92_right.bind (run row27686Orientation.signs 4 0x437575a1a451a351) = box27686_11_gram100_run0 :=
  box27686_11_gram100_run0_eq

private def box27686_11_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram100_run0 0 0 3 7 (-57959540406809) false).map Grid.toRows)
private def box27686_11_gram100_left : Option (Grid 12) := box27686_11_gram100_leftRows.map Grid.ofRows
private theorem box27686_11_gram100_left_eq : splitChild? row27686Orientation.signs box27686_11_gram100_run0 0 0 3 7 (-57959540406809) false = box27686_11_gram100_left := by decide +kernel

private def box27686_11_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram100_run0 0 0 3 7 (-57959540406809) true).map Grid.toRows)
private def box27686_11_gram100_right : Option (Grid 12) := box27686_11_gram100_rightRows.map Grid.ofRows
private theorem box27686_11_gram100_right_eq : splitChild? row27686Orientation.signs box27686_11_gram100_run0 0 0 3 7 (-57959540406809) true = box27686_11_gram100_right := by decide +kernel

private def box27686_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram100_left.bind (run row27686Orientation.signs 11 0x73a8a3748793437173419870a470713087a3a0737031))).map Grid.toRows)
private def box27686_11_gram101_run0 : Option (Grid 12) := box27686_11_gram101_run0Rows.map Grid.ofRows
private theorem box27686_11_gram101_run0_eq : (box27686_11_gram100_left.bind (run row27686Orientation.signs 11 0x73a8a3748793437173419870a470713087a3a0737031)) = box27686_11_gram101_run0 := by decide +kernel

private theorem box27686_11_gram101_run : box27686_11_gram100_left.bind (run row27686Orientation.signs 11 0x73a8a3748793437173419870a470713087a3a0737031) = box27686_11_gram101_run0 :=
  box27686_11_gram101_run0_eq

def box27686_11_gram101 : Tree 12 := .close 11 0x73a8a3748793437173419870a470713087a3a0737031
private theorem box27686_11_gram101_checked : box27686_11_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram100_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram101_run (by decide +kernel)

private def box27686_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram100_right.bind (run row27686Orientation.signs 32 0x98739853974085b995b873a885a787a375a387939873b573957385737541703197407130b7a873a8b39887a375a3879398739073703198709740713073a880a387939073703140319870974071304375a07487a375a380a3a0739073547175417031403143707130))).map Grid.toRows)
private def box27686_11_gram102_run0 : Option (Grid 12) := box27686_11_gram102_run0Rows.map Grid.ofRows
private theorem box27686_11_gram102_run0_eq : (box27686_11_gram100_right.bind (run row27686Orientation.signs 32 0x98739853974085b995b873a885a787a375a387939873b573957385737541703197407130b7a873a8b39887a375a3879398739073703198709740713073a880a387939073703140319870974071304375a07487a375a380a3a0739073547175417031403143707130)) = box27686_11_gram102_run0 := by decide +kernel

private def box27686_11_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram102_run0.bind (run row27686Orientation.signs 20 0x98739853974085b995b873a885a787a375a387939873b573957385737541703197407130b7a873a8))).map Grid.toRows)
private def box27686_11_gram102_run32 : Option (Grid 12) := box27686_11_gram102_run32Rows.map Grid.ofRows
private theorem box27686_11_gram102_run32_eq : (box27686_11_gram102_run0.bind (run row27686Orientation.signs 20 0x98739853974085b995b873a885a787a375a387939873b573957385737541703197407130b7a873a8)) = box27686_11_gram102_run32 := by decide +kernel

private theorem box27686_11_gram102_run : box27686_11_gram100_right.bind (run row27686Orientation.signs 52 0x98739853974085b995b873a885a787a375a387939873b573957385737541703197407130b7a873a8b39887a375a3879398739073703198709740713073a880a387939073703140319870974071304375a07487a375a380a3a0739073547175417031403143707130) = box27686_11_gram102_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98739853974085b995b873a885a787a375a387939873b573957385737541703197407130b7a873a8b39887a375a3879398739073703198709740713073a880a387939073703140319870974071304375a07487a375a380a3a0739073547175417031403143707130 box27686_11_gram102_run0_eq (box27686_11_gram102_run32_eq)

def box27686_11_gram102 : Tree 12 := .close 52 0x98739853974085b995b873a885a787a375a387939873b573957385737541703197407130b7a873a8b39887a375a3879398739073703198709740713073a880a387939073703140319870974071304375a07487a375a380a3a0739073547175417031403143707130
private theorem box27686_11_gram102_checked : box27686_11_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram100_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram102_run (by decide +kernel)

def box27686_11_gram100 : Tree 12 := .split 4 0x437575a1a451a351 3 7 (-57959540406809) box27686_11_gram101 box27686_11_gram102
private theorem box27686_11_gram100_checked : box27686_11_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram92_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram100_run box27686_11_gram100_left_eq box27686_11_gram100_right_eq box27686_11_gram101_checked box27686_11_gram102_checked

def box27686_11_gram92 : Tree 12 := .split 9 0x9740a97495749174a4715471974175417031 1 10 (159384271114961) box27686_11_gram93 box27686_11_gram100
private theorem box27686_11_gram92_checked : box27686_11_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram91_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram92_run box27686_11_gram92_left_eq box27686_11_gram92_right_eq box27686_11_gram93_checked box27686_11_gram100_checked

private theorem box27686_11_gram103_run : box27686_11_gram91_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram91_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram91_right

private def box27686_11_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram91_right 0 0 1 10 (159384271114961) false).map Grid.toRows)
private def box27686_11_gram103_left : Option (Grid 12) := box27686_11_gram103_leftRows.map Grid.ofRows
private theorem box27686_11_gram103_left_eq : splitChild? row27686Orientation.signs box27686_11_gram91_right 0 0 1 10 (159384271114961) false = box27686_11_gram103_left := by decide +kernel

private def box27686_11_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram91_right 0 0 1 10 (159384271114961) true).map Grid.toRows)
private def box27686_11_gram103_right : Option (Grid 12) := box27686_11_gram103_rightRows.map Grid.ofRows
private theorem box27686_11_gram103_right_eq : splitChild? row27686Orientation.signs box27686_11_gram91_right 0 0 1 10 (159384271114961) true = box27686_11_gram103_right := by decide +kernel

private def box27686_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram103_left.bind (run row27686Orientation.signs 7 0x954140314371437575a154a1a471))).map Grid.toRows)
private def box27686_11_gram104_run0 : Option (Grid 12) := box27686_11_gram104_run0Rows.map Grid.ofRows
private theorem box27686_11_gram104_run0_eq : (box27686_11_gram103_left.bind (run row27686Orientation.signs 7 0x954140314371437575a154a1a471)) = box27686_11_gram104_run0 := by decide +kernel

private theorem box27686_11_gram104_run : box27686_11_gram103_left.bind (run row27686Orientation.signs 7 0x954140314371437575a154a1a471) = box27686_11_gram104_run0 :=
  box27686_11_gram104_run0_eq

private def box27686_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram104_run0 0 0 1 7 (-136074157382388) false).map Grid.toRows)
private def box27686_11_gram104_left : Option (Grid 12) := box27686_11_gram104_leftRows.map Grid.ofRows
private theorem box27686_11_gram104_left_eq : splitChild? row27686Orientation.signs box27686_11_gram104_run0 0 0 1 7 (-136074157382388) false = box27686_11_gram104_left := by decide +kernel

private def box27686_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram104_run0 0 0 1 7 (-136074157382388) true).map Grid.toRows)
private def box27686_11_gram104_right : Option (Grid 12) := box27686_11_gram104_rightRows.map Grid.ofRows
private theorem box27686_11_gram104_right_eq : splitChild? row27686Orientation.signs box27686_11_gram104_run0 0 0 1 7 (-136074157382388) true = box27686_11_gram104_right := by decide +kernel

private def box27686_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram104_left.bind (run row27686Orientation.signs 14 0x87939831b1939173974091409073703140319740a471437173417031))).map Grid.toRows)
private def box27686_11_gram105_run0 : Option (Grid 12) := box27686_11_gram105_run0Rows.map Grid.ofRows
private theorem box27686_11_gram105_run0_eq : (box27686_11_gram104_left.bind (run row27686Orientation.signs 14 0x87939831b1939173974091409073703140319740a471437173417031)) = box27686_11_gram105_run0 := by decide +kernel

private theorem box27686_11_gram105_run : box27686_11_gram104_left.bind (run row27686Orientation.signs 14 0x87939831b1939173974091409073703140319740a471437173417031) = box27686_11_gram105_run0 :=
  box27686_11_gram105_run0_eq

private def box27686_11_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram105_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram105_left : Option (Grid 12) := box27686_11_gram105_leftRows.map Grid.ofRows
private theorem box27686_11_gram105_left_eq : splitChild? row27686Orientation.signs box27686_11_gram105_run0 0 0 1 10 (136074157382387) false = box27686_11_gram105_left := by decide +kernel

private def box27686_11_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram105_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram105_right : Option (Grid 12) := box27686_11_gram105_rightRows.map Grid.ofRows
private theorem box27686_11_gram105_right_eq : splitChild? row27686Orientation.signs box27686_11_gram105_run0 0 0 1 10 (136074157382387) true = box27686_11_gram105_right := by decide +kernel

private def box27686_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram105_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_11_gram106_run0 : Option (Grid 12) := box27686_11_gram106_run0Rows.map Grid.ofRows
private theorem box27686_11_gram106_run0_eq : (box27686_11_gram105_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_11_gram106_run0 := by decide +kernel

private theorem box27686_11_gram106_run : box27686_11_gram105_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_11_gram106_run0 :=
  box27686_11_gram106_run0_eq

def box27686_11_gram106 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_11_gram106_checked : box27686_11_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram105_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram106_run (by decide +kernel)

private def box27686_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram105_right.bind (run row27686Orientation.signs 32 0xb7a8b79587a375a3b5739573ba81b78195b8b7a8b398b198a38785a487a375a3849398738573a47381739870a38787a385a7a38787a387939870a38787a380a3754375a154a1a471a371a041))).map Grid.toRows)
private def box27686_11_gram107_run0 : Option (Grid 12) := box27686_11_gram107_run0Rows.map Grid.ofRows
private theorem box27686_11_gram107_run0_eq : (box27686_11_gram105_right.bind (run row27686Orientation.signs 32 0xb7a8b79587a375a3b5739573ba81b78195b8b7a8b398b198a38785a487a375a3849398738573a47381739870a38787a385a7a38787a387939870a38787a380a3754375a154a1a471a371a041)) = box27686_11_gram107_run0 := by decide +kernel

private def box27686_11_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram107_run0.bind (run row27686Orientation.signs 6 0xb7a8b79587a375a3b5739573))).map Grid.toRows)
private def box27686_11_gram107_run32 : Option (Grid 12) := box27686_11_gram107_run32Rows.map Grid.ofRows
private theorem box27686_11_gram107_run32_eq : (box27686_11_gram107_run0.bind (run row27686Orientation.signs 6 0xb7a8b79587a375a3b5739573)) = box27686_11_gram107_run32 := by decide +kernel

private theorem box27686_11_gram107_run : box27686_11_gram105_right.bind (run row27686Orientation.signs 38 0xb7a8b79587a375a3b5739573ba81b78195b8b7a8b398b198a38785a487a375a3849398738573a47381739870a38787a385a7a38787a387939870a38787a380a3754375a154a1a471a371a041) = box27686_11_gram107_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb7a8b79587a375a3b5739573ba81b78195b8b7a8b398b198a38785a487a375a3849398738573a47381739870a38787a385a7a38787a387939870a38787a380a3754375a154a1a471a371a041 box27686_11_gram107_run0_eq (box27686_11_gram107_run32_eq)

def box27686_11_gram107 : Tree 12 := .close 38 0xb7a8b79587a375a3b5739573ba81b78195b8b7a8b398b198a38785a487a375a3849398738573a47381739870a38787a385a7a38787a387939870a38787a380a3754375a154a1a471a371a041
private theorem box27686_11_gram107_checked : box27686_11_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram105_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram107_run (by decide +kernel)

def box27686_11_gram105 : Tree 12 := .split 14 0x87939831b1939173974091409073703140319740a471437173417031 1 10 (136074157382387) box27686_11_gram106 box27686_11_gram107
private theorem box27686_11_gram105_checked : box27686_11_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram104_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram105_run box27686_11_gram105_left_eq box27686_11_gram105_right_eq box27686_11_gram106_checked box27686_11_gram107_checked

private def box27686_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram104_right.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_11_gram108_run0 : Option (Grid 12) := box27686_11_gram108_run0Rows.map Grid.ofRows
private theorem box27686_11_gram108_run0_eq : (box27686_11_gram104_right.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_11_gram108_run0 := by decide +kernel

private theorem box27686_11_gram108_run : box27686_11_gram104_right.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_11_gram108_run0 :=
  box27686_11_gram108_run0_eq

def box27686_11_gram108 : Tree 12 := .close 3 0x417343717341
private theorem box27686_11_gram108_checked : box27686_11_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram104_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram108_run (by decide +kernel)

def box27686_11_gram104 : Tree 12 := .split 7 0x954140314371437575a154a1a471 1 7 (-136074157382388) box27686_11_gram105 box27686_11_gram108
private theorem box27686_11_gram104_checked : box27686_11_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram103_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram104_run box27686_11_gram104_left_eq box27686_11_gram104_right_eq box27686_11_gram105_checked box27686_11_gram108_checked

private def box27686_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram103_right.bind (run row27686Orientation.signs 15 0x917397409741a9317031403187a3914343717341437575a154a1a451a351))).map Grid.toRows)
private def box27686_11_gram109_run0 : Option (Grid 12) := box27686_11_gram109_run0Rows.map Grid.ofRows
private theorem box27686_11_gram109_run0_eq : (box27686_11_gram103_right.bind (run row27686Orientation.signs 15 0x917397409741a9317031403187a3914343717341437575a154a1a451a351)) = box27686_11_gram109_run0 := by decide +kernel

private theorem box27686_11_gram109_run : box27686_11_gram103_right.bind (run row27686Orientation.signs 15 0x917397409741a9317031403187a3914343717341437575a154a1a451a351) = box27686_11_gram109_run0 :=
  box27686_11_gram109_run0_eq

private def box27686_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram109_run0 0 0 1 7 (-136074157382388) false).map Grid.toRows)
private def box27686_11_gram109_left : Option (Grid 12) := box27686_11_gram109_leftRows.map Grid.ofRows
private theorem box27686_11_gram109_left_eq : splitChild? row27686Orientation.signs box27686_11_gram109_run0 0 0 1 7 (-136074157382388) false = box27686_11_gram109_left := by decide +kernel

private def box27686_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram109_run0 0 0 1 7 (-136074157382388) true).map Grid.toRows)
private def box27686_11_gram109_right : Option (Grid 12) := box27686_11_gram109_rightRows.map Grid.ofRows
private theorem box27686_11_gram109_right_eq : splitChild? row27686Orientation.signs box27686_11_gram109_run0 0 0 1 7 (-136074157382388) true = box27686_11_gram109_right := by decide +kernel

private def box27686_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram109_left.bind (run row27686Orientation.signs 25 0xb753b3a9a9b8b7a875a3ba83b783a973b398a3878793978398739870974087a38793907380739743a9719871437173417031))).map Grid.toRows)
private def box27686_11_gram110_run0 : Option (Grid 12) := box27686_11_gram110_run0Rows.map Grid.ofRows
private theorem box27686_11_gram110_run0_eq : (box27686_11_gram109_left.bind (run row27686Orientation.signs 25 0xb753b3a9a9b8b7a875a3ba83b783a973b398a3878793978398739870974087a38793907380739743a9719871437173417031)) = box27686_11_gram110_run0 := by decide +kernel

private theorem box27686_11_gram110_run : box27686_11_gram109_left.bind (run row27686Orientation.signs 25 0xb753b3a9a9b8b7a875a3ba83b783a973b398a3878793978398739870974087a38793907380739743a9719871437173417031) = box27686_11_gram110_run0 :=
  box27686_11_gram110_run0_eq

def box27686_11_gram110 : Tree 12 := .close 25 0xb753b3a9a9b8b7a875a3ba83b783a973b398a3878793978398739870974087a38793907380739743a9719871437173417031
private theorem box27686_11_gram110_checked : box27686_11_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram109_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram110_run (by decide +kernel)

private def box27686_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram109_right.bind (run row27686Orientation.signs 2 0x41734371))).map Grid.toRows)
private def box27686_11_gram111_run0 : Option (Grid 12) := box27686_11_gram111_run0Rows.map Grid.ofRows
private theorem box27686_11_gram111_run0_eq : (box27686_11_gram109_right.bind (run row27686Orientation.signs 2 0x41734371)) = box27686_11_gram111_run0 := by decide +kernel

private theorem box27686_11_gram111_run : box27686_11_gram109_right.bind (run row27686Orientation.signs 2 0x41734371) = box27686_11_gram111_run0 :=
  box27686_11_gram111_run0_eq

def box27686_11_gram111 : Tree 12 := .close 2 0x41734371
private theorem box27686_11_gram111_checked : box27686_11_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram109_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram111_run (by decide +kernel)

def box27686_11_gram109 : Tree 12 := .split 15 0x917397409741a9317031403187a3914343717341437575a154a1a451a351 1 7 (-136074157382388) box27686_11_gram110 box27686_11_gram111
private theorem box27686_11_gram109_checked : box27686_11_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram103_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram109_run box27686_11_gram109_left_eq box27686_11_gram109_right_eq box27686_11_gram110_checked box27686_11_gram111_checked

def box27686_11_gram103 : Tree 12 := .split 0 0x0 1 10 (159384271114961) box27686_11_gram104 box27686_11_gram109
private theorem box27686_11_gram103_checked : box27686_11_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram91_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram103_run box27686_11_gram103_left_eq box27686_11_gram103_right_eq box27686_11_gram104_checked box27686_11_gram109_checked

def box27686_11_gram91 : Tree 12 := .split 1 0x75a3 1 7 (-159384271114962) box27686_11_gram92 box27686_11_gram103
theorem box27686_11_gram91_checked : box27686_11_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram90_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram91_run box27686_11_gram91_left_eq box27686_11_gram91_right_eq box27686_11_gram92_checked box27686_11_gram103_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

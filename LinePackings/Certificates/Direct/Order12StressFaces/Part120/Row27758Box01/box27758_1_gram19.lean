module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box01.Bounds

/-! # Gram checks for row 27758 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_1_gram19_run : box27758_1_gram18_left.bind (run row27758Orientation.signs 0 0x0) = box27758_1_gram18_left :=
  run_from_zero row27758Orientation.signs 0 box27758_1_gram18_left

private def box27758_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram18_left 0 0 4 6 (-65744366799136) false).map Grid.toRows)
private def box27758_1_gram19_left : Option (Grid 12) := box27758_1_gram19_leftRows.map Grid.ofRows
private theorem box27758_1_gram19_left_eq : splitChild? row27758Orientation.signs box27758_1_gram18_left 0 0 4 6 (-65744366799136) false = box27758_1_gram19_left := by decide +kernel

private def box27758_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram18_left 0 0 4 6 (-65744366799136) true).map Grid.toRows)
private def box27758_1_gram19_right : Option (Grid 12) := box27758_1_gram19_rightRows.map Grid.ofRows
private theorem box27758_1_gram19_right_eq : splitChild? row27758Orientation.signs box27758_1_gram18_left 0 0 4 6 (-65744366799136) true = box27758_1_gram19_right := by decide +kernel

private theorem box27758_1_gram20_run : box27758_1_gram19_left.bind (run row27758Orientation.signs 0 0x0) = box27758_1_gram19_left :=
  run_from_zero row27758Orientation.signs 0 box27758_1_gram19_left

private def box27758_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram19_left 0 0 1 9 (85130682984261) false).map Grid.toRows)
private def box27758_1_gram20_left : Option (Grid 12) := box27758_1_gram20_leftRows.map Grid.ofRows
private theorem box27758_1_gram20_left_eq : splitChild? row27758Orientation.signs box27758_1_gram19_left 0 0 1 9 (85130682984261) false = box27758_1_gram20_left := by decide +kernel

private def box27758_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram19_left 0 0 1 9 (85130682984261) true).map Grid.toRows)
private def box27758_1_gram20_right : Option (Grid 12) := box27758_1_gram20_rightRows.map Grid.ofRows
private theorem box27758_1_gram20_right_eq : splitChild? row27758Orientation.signs box27758_1_gram19_left 0 0 1 9 (85130682984261) true = box27758_1_gram20_right := by decide +kernel

private def box27758_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram20_left.bind (run row27758Orientation.signs 8 0x70627694609470549053759150919741))).map Grid.toRows)
private def box27758_1_gram21_run0 : Option (Grid 12) := box27758_1_gram21_run0Rows.map Grid.ofRows
private theorem box27758_1_gram21_run0_eq : (box27758_1_gram20_left.bind (run row27758Orientation.signs 8 0x70627694609470549053759150919741)) = box27758_1_gram21_run0 := by decide +kernel

private theorem box27758_1_gram21_run : box27758_1_gram20_left.bind (run row27758Orientation.signs 8 0x70627694609470549053759150919741) = box27758_1_gram21_run0 :=
  box27758_1_gram21_run0_eq

def box27758_1_gram21 : Tree 12 := .close 8 0x70627694609470549053759150919741
private theorem box27758_1_gram21_checked : box27758_1_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram21_run (by decide +kernel)

private def box27758_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram20_right.bind (run row27758Orientation.signs 8 0x90539540905353414031954043915091))).map Grid.toRows)
private def box27758_1_gram22_run0 : Option (Grid 12) := box27758_1_gram22_run0Rows.map Grid.ofRows
private theorem box27758_1_gram22_run0_eq : (box27758_1_gram20_right.bind (run row27758Orientation.signs 8 0x90539540905353414031954043915091)) = box27758_1_gram22_run0 := by decide +kernel

private theorem box27758_1_gram22_run : box27758_1_gram20_right.bind (run row27758Orientation.signs 8 0x90539540905353414031954043915091) = box27758_1_gram22_run0 :=
  box27758_1_gram22_run0_eq

private def box27758_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram22_run0 0 0 4 6 (-88874764824677) false).map Grid.toRows)
private def box27758_1_gram22_left : Option (Grid 12) := box27758_1_gram22_leftRows.map Grid.ofRows
private theorem box27758_1_gram22_left_eq : splitChild? row27758Orientation.signs box27758_1_gram22_run0 0 0 4 6 (-88874764824677) false = box27758_1_gram22_left := by decide +kernel

private def box27758_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram22_run0 0 0 4 6 (-88874764824677) true).map Grid.toRows)
private def box27758_1_gram22_right : Option (Grid 12) := box27758_1_gram22_rightRows.map Grid.ofRows
private theorem box27758_1_gram22_right_eq : splitChild? row27758Orientation.signs box27758_1_gram22_run0 0 0 4 6 (-88874764824677) true = box27758_1_gram22_right := by decide +kernel

private def box27758_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram22_left.bind (run row27758Orientation.signs 23 0x97107062769497417194976476206072706276949741719497647620705475919764762070547062759160949764))).map Grid.toRows)
private def box27758_1_gram23_run0 : Option (Grid 12) := box27758_1_gram23_run0Rows.map Grid.ofRows
private theorem box27758_1_gram23_run0_eq : (box27758_1_gram22_left.bind (run row27758Orientation.signs 23 0x97107062769497417194976476206072706276949741719497647620705475919764762070547062759160949764)) = box27758_1_gram23_run0 := by decide +kernel

private theorem box27758_1_gram23_run : box27758_1_gram22_left.bind (run row27758Orientation.signs 23 0x97107062769497417194976476206072706276949741719497647620705475919764762070547062759160949764) = box27758_1_gram23_run0 :=
  box27758_1_gram23_run0_eq

def box27758_1_gram23 : Tree 12 := .close 23 0x97107062769497417194976476206072706276949741719497647620705475919764762070547062759160949764
private theorem box27758_1_gram23_checked : box27758_1_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram23_run (by decide +kernel)

private theorem box27758_1_gram24_run : box27758_1_gram22_right.bind (run row27758Orientation.signs 0 0x0) = box27758_1_gram22_right :=
  run_from_zero row27758Orientation.signs 0 box27758_1_gram22_right

private def box27758_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram22_right 0 0 1 9 (105030028312280) false).map Grid.toRows)
private def box27758_1_gram24_left : Option (Grid 12) := box27758_1_gram24_leftRows.map Grid.ofRows
private theorem box27758_1_gram24_left_eq : splitChild? row27758Orientation.signs box27758_1_gram22_right 0 0 1 9 (105030028312280) false = box27758_1_gram24_left := by decide +kernel

private def box27758_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram22_right 0 0 1 9 (105030028312280) true).map Grid.toRows)
private def box27758_1_gram24_right : Option (Grid 12) := box27758_1_gram24_rightRows.map Grid.ofRows
private theorem box27758_1_gram24_right_eq : splitChild? row27758Orientation.signs box27758_1_gram22_right 0 0 1 9 (105030028312280) true = box27758_1_gram24_right := by decide +kernel

private def box27758_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram24_left.bind (run row27758Orientation.signs 32 0x60a5a085a875a065657485936072879180917091a871a761a061754065407620a1657594719465746174976487646072a06270627590954065407620a895609497647054905360727062759197818741854153414031762076946194609470548193905375914391509197419541))).map Grid.toRows)
private def box27758_1_gram25_run0 : Option (Grid 12) := box27758_1_gram25_run0Rows.map Grid.ofRows
private theorem box27758_1_gram25_run0_eq : (box27758_1_gram24_left.bind (run row27758Orientation.signs 32 0x60a5a085a875a065657485936072879180917091a871a761a061754065407620a1657594719465746174976487646072a06270627590954065407620a895609497647054905360727062759197818741854153414031762076946194609470548193905375914391509197419541)) = box27758_1_gram25_run0 := by decide +kernel

private def box27758_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram25_run0.bind (run row27758Orientation.signs 23 0x60a5a085a875a065657485936072879180917091a871a761a061754065407620a165759471946574617497648764))).map Grid.toRows)
private def box27758_1_gram25_run32 : Option (Grid 12) := box27758_1_gram25_run32Rows.map Grid.ofRows
private theorem box27758_1_gram25_run32_eq : (box27758_1_gram25_run0.bind (run row27758Orientation.signs 23 0x60a5a085a875a065657485936072879180917091a871a761a061754065407620a165759471946574617497648764)) = box27758_1_gram25_run32 := by decide +kernel

private theorem box27758_1_gram25_run : box27758_1_gram24_left.bind (run row27758Orientation.signs 55 0x60a5a085a875a065657485936072879180917091a871a761a061754065407620a1657594719465746174976487646072a06270627590954065407620a895609497647054905360727062759197818741854153414031762076946194609470548193905375914391509197419541) = box27758_1_gram25_run32 :=
  run_from_eq row27758Orientation.signs 32 23 0x60a5a085a875a065657485936072879180917091a871a761a061754065407620a1657594719465746174976487646072a06270627590954065407620a895609497647054905360727062759197818741854153414031762076946194609470548193905375914391509197419541 box27758_1_gram25_run0_eq (box27758_1_gram25_run32_eq)

def box27758_1_gram25 : Tree 12 := .close 55 0x60a5a085a875a065657485936072879180917091a871a761a061754065407620a1657594719465746174976487646072a06270627590954065407620a895609497647054905360727062759197818741854153414031762076946194609470548193905375914391509197419541
private theorem box27758_1_gram25_checked : box27758_1_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram25_run (by decide +kernel)

private def box27758_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram24_right.bind (run row27758Orientation.signs 32 0x7364527376323250736452737632325073645273763232506574736452737632325073645273763232505273325052737541325052a671946574976473647620527470547591976470625091426076206094705485939053759197815341403184938193439150919541))).map Grid.toRows)
private def box27758_1_gram26_run0 : Option (Grid 12) := box27758_1_gram26_run0Rows.map Grid.ofRows
private theorem box27758_1_gram26_run0_eq : (box27758_1_gram24_right.bind (run row27758Orientation.signs 32 0x7364527376323250736452737632325073645273763232506574736452737632325073645273763232505273325052737541325052a671946574976473647620527470547591976470625091426076206094705485939053759197815341403184938193439150919541)) = box27758_1_gram26_run0 := by decide +kernel

private def box27758_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram26_run0.bind (run row27758Orientation.signs 21 0x736452737632325073645273763232507364527376323250657473645273763232507364527376323250))).map Grid.toRows)
private def box27758_1_gram26_run32 : Option (Grid 12) := box27758_1_gram26_run32Rows.map Grid.ofRows
private theorem box27758_1_gram26_run32_eq : (box27758_1_gram26_run0.bind (run row27758Orientation.signs 21 0x736452737632325073645273763232507364527376323250657473645273763232507364527376323250)) = box27758_1_gram26_run32 := by decide +kernel

private theorem box27758_1_gram26_run : box27758_1_gram24_right.bind (run row27758Orientation.signs 53 0x7364527376323250736452737632325073645273763232506574736452737632325073645273763232505273325052737541325052a671946574976473647620527470547591976470625091426076206094705485939053759197815341403184938193439150919541) = box27758_1_gram26_run32 :=
  run_from_eq row27758Orientation.signs 32 21 0x7364527376323250736452737632325073645273763232506574736452737632325073645273763232505273325052737541325052a671946574976473647620527470547591976470625091426076206094705485939053759197815341403184938193439150919541 box27758_1_gram26_run0_eq (box27758_1_gram26_run32_eq)

private def box27758_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram26_run32 0 0 4 6 (-77309565811907) false).map Grid.toRows)
private def box27758_1_gram26_left : Option (Grid 12) := box27758_1_gram26_leftRows.map Grid.ofRows
private theorem box27758_1_gram26_left_eq : splitChild? row27758Orientation.signs box27758_1_gram26_run32 0 0 4 6 (-77309565811907) false = box27758_1_gram26_left := by decide +kernel

private def box27758_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram26_run32 0 0 4 6 (-77309565811907) true).map Grid.toRows)
private def box27758_1_gram26_right : Option (Grid 12) := box27758_1_gram26_rightRows.map Grid.ofRows
private theorem box27758_1_gram26_right_eq : splitChild? row27758Orientation.signs box27758_1_gram26_run32 0 0 4 6 (-77309565811907) true = box27758_1_gram26_right := by decide +kernel

private def box27758_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram26_left.bind (run row27758Orientation.signs 32 0xa054a4818451a841a45085baa1656574a182a0627632b532a8718271a761a461a261a06187412160325082968695a165719461946094657497647364b27352735263925332506540))).map Grid.toRows)
private def box27758_1_gram27_run0 : Option (Grid 12) := box27758_1_gram27_run0Rows.map Grid.ofRows
private theorem box27758_1_gram27_run0_eq : (box27758_1_gram26_left.bind (run row27758Orientation.signs 32 0xa054a4818451a841a45085baa1656574a182a0627632b532a8718271a761a461a261a06187412160325082968695a165719461946094657497647364b27352735263925332506540)) = box27758_1_gram27_run0 := by decide +kernel

private def box27758_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram27_run0.bind (run row27758Orientation.signs 4 0xa054a4818451a841))).map Grid.toRows)
private def box27758_1_gram27_run32 : Option (Grid 12) := box27758_1_gram27_run32Rows.map Grid.ofRows
private theorem box27758_1_gram27_run32_eq : (box27758_1_gram27_run0.bind (run row27758Orientation.signs 4 0xa054a4818451a841)) = box27758_1_gram27_run32 := by decide +kernel

private theorem box27758_1_gram27_run : box27758_1_gram26_left.bind (run row27758Orientation.signs 36 0xa054a4818451a841a45085baa1656574a182a0627632b532a8718271a761a461a261a06187412160325082968695a165719461946094657497647364b27352735263925332506540) = box27758_1_gram27_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0xa054a4818451a841a45085baa1656574a182a0627632b532a8718271a761a461a261a06187412160325082968695a165719461946094657497647364b27352735263925332506540 box27758_1_gram27_run0_eq (box27758_1_gram27_run32_eq)

def box27758_1_gram27 : Tree 12 := .close 36 0xa054a4818451a841a45085baa1656574a182a0627632b532a8718271a761a461a261a06187412160325082968695a165719461946094657497647364b27352735263925332506540
private theorem box27758_1_gram27_checked : box27758_1_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram27_run (by decide +kernel)

private def box27758_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram26_right.bind (run row27758Orientation.signs 14 0x85bab532a871a7618741325052a6a16561946574b273526376323250))).map Grid.toRows)
private def box27758_1_gram28_run0 : Option (Grid 12) := box27758_1_gram28_run0Rows.map Grid.ofRows
private theorem box27758_1_gram28_run0_eq : (box27758_1_gram26_right.bind (run row27758Orientation.signs 14 0x85bab532a871a7618741325052a6a16561946574b273526376323250)) = box27758_1_gram28_run0 := by decide +kernel

private theorem box27758_1_gram28_run : box27758_1_gram26_right.bind (run row27758Orientation.signs 14 0x85bab532a871a7618741325052a6a16561946574b273526376323250) = box27758_1_gram28_run0 :=
  box27758_1_gram28_run0_eq

def box27758_1_gram28 : Tree 12 := .close 14 0x85bab532a871a7618741325052a6a16561946574b273526376323250
private theorem box27758_1_gram28_checked : box27758_1_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram28_run (by decide +kernel)

def box27758_1_gram26 : Tree 12 := .split 53 0x7364527376323250736452737632325073645273763232506574736452737632325073645273763232505273325052737541325052a671946574976473647620527470547591976470625091426076206094705485939053759197815341403184938193439150919541 4 6 (-77309565811907) box27758_1_gram27 box27758_1_gram28
private theorem box27758_1_gram26_checked : box27758_1_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram26_run box27758_1_gram26_left_eq box27758_1_gram26_right_eq box27758_1_gram27_checked box27758_1_gram28_checked

def box27758_1_gram24 : Tree 12 := .split 0 0x0 1 9 (105030028312280) box27758_1_gram25 box27758_1_gram26
private theorem box27758_1_gram24_checked : box27758_1_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram24_run box27758_1_gram24_left_eq box27758_1_gram24_right_eq box27758_1_gram25_checked box27758_1_gram26_checked

def box27758_1_gram22 : Tree 12 := .split 8 0x90539540905353414031954043915091 4 6 (-88874764824677) box27758_1_gram23 box27758_1_gram24
private theorem box27758_1_gram22_checked : box27758_1_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram22_run box27758_1_gram22_left_eq box27758_1_gram22_right_eq box27758_1_gram23_checked box27758_1_gram24_checked

def box27758_1_gram20 : Tree 12 := .split 0 0x0 1 9 (85130682984261) box27758_1_gram21 box27758_1_gram22
private theorem box27758_1_gram20_checked : box27758_1_gram20.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram20_run box27758_1_gram20_left_eq box27758_1_gram20_right_eq box27758_1_gram21_checked box27758_1_gram22_checked

private theorem box27758_1_gram29_run : box27758_1_gram19_right.bind (run row27758Orientation.signs 0 0x0) = box27758_1_gram19_right :=
  run_from_zero row27758Orientation.signs 0 box27758_1_gram19_right

private def box27758_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram19_right 0 0 1 9 (85130682984261) false).map Grid.toRows)
private def box27758_1_gram29_left : Option (Grid 12) := box27758_1_gram29_leftRows.map Grid.ofRows
private theorem box27758_1_gram29_left_eq : splitChild? row27758Orientation.signs box27758_1_gram19_right 0 0 1 9 (85130682984261) false = box27758_1_gram29_left := by decide +kernel

private def box27758_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram19_right 0 0 1 9 (85130682984261) true).map Grid.toRows)
private def box27758_1_gram29_right : Option (Grid 12) := box27758_1_gram29_rightRows.map Grid.ofRows
private theorem box27758_1_gram29_right_eq : splitChild? row27758Orientation.signs box27758_1_gram19_right 0 0 1 9 (85130682984261) true = box27758_1_gram29_right := by decide +kernel

private def box27758_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram29_left.bind (run row27758Orientation.signs 32 0xa0512130a1548490a4506072a05132507320521052a6a896869465947394a15470548593a4509540213080915091a0513250a1548193809391539053a06253414031a950a4507620521052a6a4956594609390536072a0627591439150915341a95095407054609391539053a06275914391a051974153414031609391539053539143915091))).map Grid.toRows)
private def box27758_1_gram30_run0 : Option (Grid 12) := box27758_1_gram30_run0Rows.map Grid.ofRows
private theorem box27758_1_gram30_run0_eq : (box27758_1_gram29_left.bind (run row27758Orientation.signs 32 0xa0512130a1548490a4506072a05132507320521052a6a896869465947394a15470548593a4509540213080915091a0513250a1548193809391539053a06253414031a950a4507620521052a6a4956594609390536072a0627591439150915341a95095407054609391539053a06275914391a051974153414031609391539053539143915091)) = box27758_1_gram30_run0 := by decide +kernel

private def box27758_1_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram30_run0.bind (run row27758Orientation.signs 32 0xa0512130a1548490a4506072a05132507320521052a6a896869465947394a15470548593a4509540213080915091a0513250a1548193809391539053a06253414031a950a450))).map Grid.toRows)
private def box27758_1_gram30_run32 : Option (Grid 12) := box27758_1_gram30_run32Rows.map Grid.ofRows
private theorem box27758_1_gram30_run32_eq : (box27758_1_gram30_run0.bind (run row27758Orientation.signs 32 0xa0512130a1548490a4506072a05132507320521052a6a896869465947394a15470548593a4509540213080915091a0513250a1548193809391539053a06253414031a950a450)) = box27758_1_gram30_run32 := by decide +kernel

private def box27758_1_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram30_run32.bind (run row27758Orientation.signs 3 0xa0512130a154))).map Grid.toRows)
private def box27758_1_gram30_run64 : Option (Grid 12) := box27758_1_gram30_run64Rows.map Grid.ofRows
private theorem box27758_1_gram30_run64_eq : (box27758_1_gram30_run32.bind (run row27758Orientation.signs 3 0xa0512130a154)) = box27758_1_gram30_run64 := by decide +kernel

private theorem box27758_1_gram30_run : box27758_1_gram29_left.bind (run row27758Orientation.signs 67 0xa0512130a1548490a4506072a05132507320521052a6a896869465947394a15470548593a4509540213080915091a0513250a1548193809391539053a06253414031a950a4507620521052a6a4956594609390536072a0627591439150915341a95095407054609391539053a06275914391a051974153414031609391539053539143915091) = box27758_1_gram30_run64 :=
  run_from_eq row27758Orientation.signs 32 35 0xa0512130a1548490a4506072a05132507320521052a6a896869465947394a15470548593a4509540213080915091a0513250a1548193809391539053a06253414031a950a4507620521052a6a4956594609390536072a0627591439150915341a95095407054609391539053a06275914391a051974153414031609391539053539143915091 box27758_1_gram30_run0_eq (run_from_eq row27758Orientation.signs 32 3 0xa0512130a1548490a4506072a05132507320521052a6a896869465947394a15470548593a4509540213080915091a0513250a1548193809391539053a06253414031a950a450 box27758_1_gram30_run32_eq (box27758_1_gram30_run64_eq))

private def box27758_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram30_run64 0 0 4 6 (-42613968773596) false).map Grid.toRows)
private def box27758_1_gram30_left : Option (Grid 12) := box27758_1_gram30_leftRows.map Grid.ofRows
private theorem box27758_1_gram30_left_eq : splitChild? row27758Orientation.signs box27758_1_gram30_run64 0 0 4 6 (-42613968773596) false = box27758_1_gram30_left := by decide +kernel

private def box27758_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram30_run64 0 0 4 6 (-42613968773596) true).map Grid.toRows)
private def box27758_1_gram30_right : Option (Grid 12) := box27758_1_gram30_rightRows.map Grid.ofRows
private theorem box27758_1_gram30_right_eq : splitChild? row27758Orientation.signs box27758_1_gram30_run64 0 0 4 6 (-42613968773596) true = box27758_1_gram30_right := by decide +kernel

private def box27758_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram30_left.bind (run row27758Orientation.signs 32 0x85a28271a84152a021a0829092509540a296829640a57194a184a0849764a064a154527321739253607276328791974152a0a950a450925032507320521052a6a2967194a0846574976473647054a0627591a051a95092502130762052a67094609465749764a1547632a45032505210))).map Grid.toRows)
private def box27758_1_gram31_run0 : Option (Grid 12) := box27758_1_gram31_run0Rows.map Grid.ofRows
private theorem box27758_1_gram31_run0_eq : (box27758_1_gram30_left.bind (run row27758Orientation.signs 32 0x85a28271a84152a021a0829092509540a296829640a57194a184a0849764a064a154527321739253607276328791974152a0a950a450925032507320521052a6a2967194a0846574976473647054a0627591a051a95092502130762052a67094609465749764a1547632a45032505210)) = box27758_1_gram31_run0 := by decide +kernel

private def box27758_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram31_run0.bind (run row27758Orientation.signs 24 0x85a28271a84152a021a0829092509540a296829640a57194a184a0849764a064a1545273217392536072763287919741))).map Grid.toRows)
private def box27758_1_gram31_run32 : Option (Grid 12) := box27758_1_gram31_run32Rows.map Grid.ofRows
private theorem box27758_1_gram31_run32_eq : (box27758_1_gram31_run0.bind (run row27758Orientation.signs 24 0x85a28271a84152a021a0829092509540a296829640a57194a184a0849764a064a1545273217392536072763287919741)) = box27758_1_gram31_run32 := by decide +kernel

private theorem box27758_1_gram31_run : box27758_1_gram30_left.bind (run row27758Orientation.signs 56 0x85a28271a84152a021a0829092509540a296829640a57194a184a0849764a064a154527321739253607276328791974152a0a950a450925032507320521052a6a2967194a0846574976473647054a0627591a051a95092502130762052a67094609465749764a1547632a45032505210) = box27758_1_gram31_run32 :=
  run_from_eq row27758Orientation.signs 32 24 0x85a28271a84152a021a0829092509540a296829640a57194a184a0849764a064a154527321739253607276328791974152a0a950a450925032507320521052a6a2967194a0846574976473647054a0627591a051a95092502130762052a67094609465749764a1547632a45032505210 box27758_1_gram31_run0_eq (box27758_1_gram31_run32_eq)

def box27758_1_gram31 : Tree 12 := .close 56 0x85a28271a84152a021a0829092509540a296829640a57194a184a0849764a064a154527321739253607276328791974152a0a950a450925032507320521052a6a2967194a0846574976473647054a0627591a051a95092502130762052a67094609465749764a1547632a45032505210
private theorem box27758_1_gram31_checked : box27758_1_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram31_run (by decide +kernel)

private def box27758_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram30_right.bind (run row27758Orientation.signs 14 0xa263a253a35232505210a39852a6a896a296a98686946594a9509250))).map Grid.toRows)
private def box27758_1_gram32_run0 : Option (Grid 12) := box27758_1_gram32_run0Rows.map Grid.ofRows
private theorem box27758_1_gram32_run0_eq : (box27758_1_gram30_right.bind (run row27758Orientation.signs 14 0xa263a253a35232505210a39852a6a896a296a98686946594a9509250)) = box27758_1_gram32_run0 := by decide +kernel

private theorem box27758_1_gram32_run : box27758_1_gram30_right.bind (run row27758Orientation.signs 14 0xa263a253a35232505210a39852a6a896a296a98686946594a9509250) = box27758_1_gram32_run0 :=
  box27758_1_gram32_run0_eq

def box27758_1_gram32 : Tree 12 := .close 14 0xa263a253a35232505210a39852a6a896a296a98686946594a9509250
private theorem box27758_1_gram32_checked : box27758_1_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram32_run (by decide +kernel)

def box27758_1_gram30 : Tree 12 := .split 67 0xa0512130a1548490a4506072a05132507320521052a6a896869465947394a15470548593a4509540213080915091a0513250a1548193809391539053a06253414031a950a4507620521052a6a4956594609390536072a0627591439150915341a95095407054609391539053a06275914391a051974153414031609391539053539143915091 4 6 (-42613968773596) box27758_1_gram31 box27758_1_gram32
private theorem box27758_1_gram30_checked : box27758_1_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram30_run box27758_1_gram30_left_eq box27758_1_gram30_right_eq box27758_1_gram31_checked box27758_1_gram32_checked

private def box27758_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram29_right.bind (run row27758Orientation.signs 7 0x6094403152106194819343915091))).map Grid.toRows)
private def box27758_1_gram33_run0 : Option (Grid 12) := box27758_1_gram33_run0Rows.map Grid.ofRows
private theorem box27758_1_gram33_run0_eq : (box27758_1_gram29_right.bind (run row27758Orientation.signs 7 0x6094403152106194819343915091)) = box27758_1_gram33_run0 := by decide +kernel

private theorem box27758_1_gram33_run : box27758_1_gram29_right.bind (run row27758Orientation.signs 7 0x6094403152106194819343915091) = box27758_1_gram33_run0 :=
  box27758_1_gram33_run0_eq

private def box27758_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram33_run0 0 0 4 6 (-42613968773596) false).map Grid.toRows)
private def box27758_1_gram33_left : Option (Grid 12) := box27758_1_gram33_leftRows.map Grid.ofRows
private theorem box27758_1_gram33_left_eq : splitChild? row27758Orientation.signs box27758_1_gram33_run0 0 0 4 6 (-42613968773596) false = box27758_1_gram33_left := by decide +kernel

private def box27758_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram33_run0 0 0 4 6 (-42613968773596) true).map Grid.toRows)
private def box27758_1_gram33_right : Option (Grid 12) := box27758_1_gram33_rightRows.map Grid.ofRows
private theorem box27758_1_gram33_right_eq : splitChild? row27758Orientation.signs box27758_1_gram33_run0 0 0 4 6 (-42613968773596) true = box27758_1_gram33_right := by decide +kernel

private theorem box27758_1_gram34_run : box27758_1_gram33_left.bind (run row27758Orientation.signs 0 0x0) = box27758_1_gram33_left :=
  run_from_zero row27758Orientation.signs 0 box27758_1_gram33_left

private def box27758_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram33_left 0 0 1 9 (105030028312280) false).map Grid.toRows)
private def box27758_1_gram34_left : Option (Grid 12) := box27758_1_gram34_leftRows.map Grid.ofRows
private theorem box27758_1_gram34_left_eq : splitChild? row27758Orientation.signs box27758_1_gram33_left 0 0 1 9 (105030028312280) false = box27758_1_gram34_left := by decide +kernel

private def box27758_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram33_left 0 0 1 9 (105030028312280) true).map Grid.toRows)
private def box27758_1_gram34_right : Option (Grid 12) := box27758_1_gram34_rightRows.map Grid.ofRows
private theorem box27758_1_gram34_right_eq : splitChild? row27758Orientation.signs box27758_1_gram33_left 0 0 1 9 (105030028312280) true = box27758_1_gram34_right := by decide +kernel

private def box27758_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram34_left.bind (run row27758Orientation.signs 32 0xa062a281a0518250213085ba52a682968695a16565746174217392537632b532a871a76132506198b28752a682968695a1657194657497648764736452639253763275918741849032506198a895736485935273526376323250521052a68694609497647364905380919540654021307620709460947054659390537591849197815341403161948193439150919541))).map Grid.toRows)
private def box27758_1_gram35_run0 : Option (Grid 12) := box27758_1_gram35_run0Rows.map Grid.ofRows
private theorem box27758_1_gram35_run0_eq : (box27758_1_gram34_left.bind (run row27758Orientation.signs 32 0xa062a281a0518250213085ba52a682968695a16565746174217392537632b532a871a76132506198b28752a682968695a1657194657497648764736452639253763275918741849032506198a895736485935273526376323250521052a68694609497647364905380919540654021307620709460947054659390537591849197815341403161948193439150919541)) = box27758_1_gram35_run0 := by decide +kernel

private def box27758_1_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram35_run0.bind (run row27758Orientation.signs 32 0xa062a281a0518250213085ba52a682968695a16565746174217392537632b532a871a76132506198b28752a682968695a1657194657497648764736452639253763275918741849032506198a8957364))).map Grid.toRows)
private def box27758_1_gram35_run32 : Option (Grid 12) := box27758_1_gram35_run32Rows.map Grid.ofRows
private theorem box27758_1_gram35_run32_eq : (box27758_1_gram35_run0.bind (run row27758Orientation.signs 32 0xa062a281a0518250213085ba52a682968695a16565746174217392537632b532a871a76132506198b28752a682968695a1657194657497648764736452639253763275918741849032506198a8957364)) = box27758_1_gram35_run32 := by decide +kernel

private def box27758_1_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram35_run32.bind (run row27758Orientation.signs 8 0xa062a281a0518250213085ba52a68296))).map Grid.toRows)
private def box27758_1_gram35_run64 : Option (Grid 12) := box27758_1_gram35_run64Rows.map Grid.ofRows
private theorem box27758_1_gram35_run64_eq : (box27758_1_gram35_run32.bind (run row27758Orientation.signs 8 0xa062a281a0518250213085ba52a68296)) = box27758_1_gram35_run64 := by decide +kernel

private theorem box27758_1_gram35_run : box27758_1_gram34_left.bind (run row27758Orientation.signs 72 0xa062a281a0518250213085ba52a682968695a16565746174217392537632b532a871a76132506198b28752a682968695a1657194657497648764736452639253763275918741849032506198a895736485935273526376323250521052a68694609497647364905380919540654021307620709460947054659390537591849197815341403161948193439150919541) = box27758_1_gram35_run64 :=
  run_from_eq row27758Orientation.signs 32 40 0xa062a281a0518250213085ba52a682968695a16565746174217392537632b532a871a76132506198b28752a682968695a1657194657497648764736452639253763275918741849032506198a895736485935273526376323250521052a68694609497647364905380919540654021307620709460947054659390537591849197815341403161948193439150919541 box27758_1_gram35_run0_eq (run_from_eq row27758Orientation.signs 32 8 0xa062a281a0518250213085ba52a682968695a16565746174217392537632b532a871a76132506198b28752a682968695a1657194657497648764736452639253763275918741849032506198a8957364 box27758_1_gram35_run32_eq (box27758_1_gram35_run64_eq))

def box27758_1_gram35 : Tree 12 := .close 72 0xa062a281a0518250213085ba52a682968695a16565746174217392537632b532a871a76132506198b28752a682968695a1657194657497648764736452639253763275918741849032506198a895736485935273526376323250521052a68694609497647364905380919540654021307620709460947054659390537591849197815341403161948193439150919541
private theorem box27758_1_gram35_checked : box27758_1_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram35_run (by decide +kernel)

private def box27758_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram34_right.bind (run row27758Orientation.signs 32 0x805185ba50a660a5a085b584a084657480537632a06184518490325085baa165b58461846574736452738053763275918451325085baa8969764736452737632a950a450a49573647632a061a950325052a6a1657364a0627632a06132506540762052a6a16573647054605350915261654076206094b584758461847054859365939053759180919781534150414031869473946394619484938193439150919541))).map Grid.toRows)
private def box27758_1_gram36_run0 : Option (Grid 12) := box27758_1_gram36_run0Rows.map Grid.ofRows
private theorem box27758_1_gram36_run0_eq : (box27758_1_gram34_right.bind (run row27758Orientation.signs 32 0x805185ba50a660a5a085b584a084657480537632a06184518490325085baa165b58461846574736452738053763275918451325085baa8969764736452737632a950a450a49573647632a061a950325052a6a1657364a0627632a06132506540762052a6a16573647054605350915261654076206094b584758461847054859365939053759180919781534150414031869473946394619484938193439150919541)) = box27758_1_gram36_run0 := by decide +kernel

private def box27758_1_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram36_run0.bind (run row27758Orientation.signs 32 0x805185ba50a660a5a085b584a084657480537632a06184518490325085baa165b58461846574736452738053763275918451325085baa8969764736452737632a950a450a49573647632a061a950325052a6a1657364a0627632a061325065407620))).map Grid.toRows)
private def box27758_1_gram36_run32 : Option (Grid 12) := box27758_1_gram36_run32Rows.map Grid.ofRows
private theorem box27758_1_gram36_run32_eq : (box27758_1_gram36_run0.bind (run row27758Orientation.signs 32 0x805185ba50a660a5a085b584a084657480537632a06184518490325085baa165b58461846574736452738053763275918451325085baa8969764736452737632a950a450a49573647632a061a950325052a6a1657364a0627632a061325065407620)) = box27758_1_gram36_run32 := by decide +kernel

private def box27758_1_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram36_run32.bind (run row27758Orientation.signs 17 0x805185ba50a660a5a085b584a084657480537632a06184518490325085baa165b584))).map Grid.toRows)
private def box27758_1_gram36_run64 : Option (Grid 12) := box27758_1_gram36_run64Rows.map Grid.ofRows
private theorem box27758_1_gram36_run64_eq : (box27758_1_gram36_run32.bind (run row27758Orientation.signs 17 0x805185ba50a660a5a085b584a084657480537632a06184518490325085baa165b584)) = box27758_1_gram36_run64 := by decide +kernel

private theorem box27758_1_gram36_run : box27758_1_gram34_right.bind (run row27758Orientation.signs 81 0x805185ba50a660a5a085b584a084657480537632a06184518490325085baa165b58461846574736452738053763275918451325085baa8969764736452737632a950a450a49573647632a061a950325052a6a1657364a0627632a06132506540762052a6a16573647054605350915261654076206094b584758461847054859365939053759180919781534150414031869473946394619484938193439150919541) = box27758_1_gram36_run64 :=
  run_from_eq row27758Orientation.signs 32 49 0x805185ba50a660a5a085b584a084657480537632a06184518490325085baa165b58461846574736452738053763275918451325085baa8969764736452737632a950a450a49573647632a061a950325052a6a1657364a0627632a06132506540762052a6a16573647054605350915261654076206094b584758461847054859365939053759180919781534150414031869473946394619484938193439150919541 box27758_1_gram36_run0_eq (run_from_eq row27758Orientation.signs 32 17 0x805185ba50a660a5a085b584a084657480537632a06184518490325085baa165b58461846574736452738053763275918451325085baa8969764736452737632a950a450a49573647632a061a950325052a6a1657364a0627632a061325065407620 box27758_1_gram36_run32_eq (box27758_1_gram36_run64_eq))

def box27758_1_gram36 : Tree 12 := .close 81 0x805185ba50a660a5a085b584a084657480537632a06184518490325085baa165b58461846574736452738053763275918451325085baa8969764736452737632a950a450a49573647632a061a950325052a6a1657364a0627632a06132506540762052a6a16573647054605350915261654076206094b584758461847054859365939053759180919781534150414031869473946394619484938193439150919541
private theorem box27758_1_gram36_checked : box27758_1_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram36_run (by decide +kernel)

def box27758_1_gram34 : Tree 12 := .split 0 0x0 1 9 (105030028312280) box27758_1_gram35 box27758_1_gram36
private theorem box27758_1_gram34_checked : box27758_1_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram34_run box27758_1_gram34_left_eq box27758_1_gram34_right_eq box27758_1_gram35_checked box27758_1_gram36_checked

private def box27758_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram33_right.bind (run row27758Orientation.signs 32 0x73647632736452637632325052a65263a06232506540521052a6a16573646053654021306593605353415041403132507320619852a643968694709460946184976476426540))).map Grid.toRows)
private def box27758_1_gram37_run0 : Option (Grid 12) := box27758_1_gram37_run0Rows.map Grid.ofRows
private theorem box27758_1_gram37_run0_eq : (box27758_1_gram33_right.bind (run row27758Orientation.signs 32 0x73647632736452637632325052a65263a06232506540521052a6a16573646053654021306593605353415041403132507320619852a643968694709460946184976476426540)) = box27758_1_gram37_run0 := by decide +kernel

private def box27758_1_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram37_run0.bind (run row27758Orientation.signs 3 0x736476327364))).map Grid.toRows)
private def box27758_1_gram37_run32 : Option (Grid 12) := box27758_1_gram37_run32Rows.map Grid.ofRows
private theorem box27758_1_gram37_run32_eq : (box27758_1_gram37_run0.bind (run row27758Orientation.signs 3 0x736476327364)) = box27758_1_gram37_run32 := by decide +kernel

private theorem box27758_1_gram37_run : box27758_1_gram33_right.bind (run row27758Orientation.signs 35 0x73647632736452637632325052a65263a06232506540521052a6a16573646053654021306593605353415041403132507320619852a643968694709460946184976476426540) = box27758_1_gram37_run32 :=
  run_from_eq row27758Orientation.signs 32 3 0x73647632736452637632325052a65263a06232506540521052a6a16573646053654021306593605353415041403132507320619852a643968694709460946184976476426540 box27758_1_gram37_run0_eq (box27758_1_gram37_run32_eq)

private def box27758_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram37_run32 0 0 1 9 (105030028312280) false).map Grid.toRows)
private def box27758_1_gram37_left : Option (Grid 12) := box27758_1_gram37_leftRows.map Grid.ofRows
private theorem box27758_1_gram37_left_eq : splitChild? row27758Orientation.signs box27758_1_gram37_run32 0 0 1 9 (105030028312280) false = box27758_1_gram37_left := by decide +kernel

private def box27758_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_1_gram37_run32 0 0 1 9 (105030028312280) true).map Grid.toRows)
private def box27758_1_gram37_right : Option (Grid 12) := box27758_1_gram37_rightRows.map Grid.ofRows
private theorem box27758_1_gram37_right_eq : splitChild? row27758Orientation.signs box27758_1_gram37_run32 0 0 1 9 (105030028312280) true = box27758_1_gram37_right := by decide +kernel

private def box27758_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram37_left.bind (run row27758Orientation.signs 22 0x539885a6a89686946574859365938493763275325341a95032509540639473649053763243915091a0619541))).map Grid.toRows)
private def box27758_1_gram38_run0 : Option (Grid 12) := box27758_1_gram38_run0Rows.map Grid.ofRows
private theorem box27758_1_gram38_run0_eq : (box27758_1_gram37_left.bind (run row27758Orientation.signs 22 0x539885a6a89686946574859365938493763275325341a95032509540639473649053763243915091a0619541)) = box27758_1_gram38_run0 := by decide +kernel

private theorem box27758_1_gram38_run : box27758_1_gram37_left.bind (run row27758Orientation.signs 22 0x539885a6a89686946574859365938493763275325341a95032509540639473649053763243915091a0619541) = box27758_1_gram38_run0 :=
  box27758_1_gram38_run0_eq

def box27758_1_gram38 : Tree 12 := .close 22 0x539885a6a89686946574859365938493763275325341a95032509540639473649053763243915091a0619541
private theorem box27758_1_gram38_checked : box27758_1_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram37_left = true :=
  Tree.checkToFrom_close_eq box27758_1_gram38_run (by decide +kernel)

private def box27758_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_1_gram37_right.bind (run row27758Orientation.signs 9 0x85a6a8968694859365938493539143919541))).map Grid.toRows)
private def box27758_1_gram39_run0 : Option (Grid 12) := box27758_1_gram39_run0Rows.map Grid.ofRows
private theorem box27758_1_gram39_run0_eq : (box27758_1_gram37_right.bind (run row27758Orientation.signs 9 0x85a6a8968694859365938493539143919541)) = box27758_1_gram39_run0 := by decide +kernel

private theorem box27758_1_gram39_run : box27758_1_gram37_right.bind (run row27758Orientation.signs 9 0x85a6a8968694859365938493539143919541) = box27758_1_gram39_run0 :=
  box27758_1_gram39_run0_eq

def box27758_1_gram39 : Tree 12 := .close 9 0x85a6a8968694859365938493539143919541
private theorem box27758_1_gram39_checked : box27758_1_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box27758_1_gram39_run (by decide +kernel)

def box27758_1_gram37 : Tree 12 := .split 35 0x73647632736452637632325052a65263a06232506540521052a6a16573646053654021306593605353415041403132507320619852a643968694709460946184976476426540 1 9 (105030028312280) box27758_1_gram38 box27758_1_gram39
private theorem box27758_1_gram37_checked : box27758_1_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram37_run box27758_1_gram37_left_eq box27758_1_gram37_right_eq box27758_1_gram38_checked box27758_1_gram39_checked

def box27758_1_gram33 : Tree 12 := .split 7 0x6094403152106194819343915091 4 6 (-42613968773596) box27758_1_gram34 box27758_1_gram37
private theorem box27758_1_gram33_checked : box27758_1_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram29_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram33_run box27758_1_gram33_left_eq box27758_1_gram33_right_eq box27758_1_gram34_checked box27758_1_gram37_checked

def box27758_1_gram29 : Tree 12 := .split 0 0x0 1 9 (85130682984261) box27758_1_gram30 box27758_1_gram33
private theorem box27758_1_gram29_checked : box27758_1_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box27758_1_gram29_run box27758_1_gram29_left_eq box27758_1_gram29_right_eq box27758_1_gram30_checked box27758_1_gram33_checked

def box27758_1_gram19 : Tree 12 := .split 0 0x0 4 6 (-65744366799136) box27758_1_gram20 box27758_1_gram29
theorem box27758_1_gram19_checked : box27758_1_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box27758_1_gram19_run box27758_1_gram19_left_eq box27758_1_gram19_right_eq box27758_1_gram20_checked box27758_1_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

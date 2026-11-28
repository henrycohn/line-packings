module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box08.Bounds

/-! # Gram checks for row 27719 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_8_gram1_run : box27719_8_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_8_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_8_gram0_left

private def box27719_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram0_left 0 0 1 6 (116833522949415) false).map Grid.toRows)
private def box27719_8_gram1_left : Option (Grid 12) := box27719_8_gram1_leftRows.map Grid.ofRows
private theorem box27719_8_gram1_left_eq : splitChild? row27719Orientation.signs box27719_8_gram0_left 0 0 1 6 (116833522949415) false = box27719_8_gram1_left := by decide +kernel

private def box27719_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram0_left 0 0 1 6 (116833522949415) true).map Grid.toRows)
private def box27719_8_gram1_right : Option (Grid 12) := box27719_8_gram1_rightRows.map Grid.ofRows
private theorem box27719_8_gram1_right_eq : splitChild? row27719Orientation.signs box27719_8_gram0_left 0 0 1 6 (116833522949415) true = box27719_8_gram1_right := by decide +kernel

private def box27719_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram1_left.bind (run row27719Orientation.signs 8 0xa386a98360836310a386608380616310))).map Grid.toRows)
private def box27719_8_gram2_run0 : Option (Grid 12) := box27719_8_gram2_run0Rows.map Grid.ofRows
private theorem box27719_8_gram2_run0_eq : (box27719_8_gram1_left.bind (run row27719Orientation.signs 8 0xa386a98360836310a386608380616310)) = box27719_8_gram2_run0 := by decide +kernel

private theorem box27719_8_gram2_run : box27719_8_gram1_left.bind (run row27719Orientation.signs 8 0xa386a98360836310a386608380616310) = box27719_8_gram2_run0 :=
  box27719_8_gram2_run0_eq

private def box27719_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram2_run0 0 0 1 6 (71693881273668) false).map Grid.toRows)
private def box27719_8_gram2_left : Option (Grid 12) := box27719_8_gram2_leftRows.map Grid.ofRows
private theorem box27719_8_gram2_left_eq : splitChild? row27719Orientation.signs box27719_8_gram2_run0 0 0 1 6 (71693881273668) false = box27719_8_gram2_left := by decide +kernel

private def box27719_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram2_run0 0 0 1 6 (71693881273668) true).map Grid.toRows)
private def box27719_8_gram2_right : Option (Grid 12) := box27719_8_gram2_rightRows.map Grid.ofRows
private theorem box27719_8_gram2_right_eq : splitChild? row27719Orientation.signs box27719_8_gram2_run0 0 0 1 6 (71693881273668) true = box27719_8_gram2_right := by decide +kernel

private def box27719_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram2_left.bind (run row27719Orientation.signs 12 0x613063b9b3a8a386b3a5ba6596a36083a653ba6180616310))).map Grid.toRows)
private def box27719_8_gram3_run0 : Option (Grid 12) := box27719_8_gram3_run0Rows.map Grid.ofRows
private theorem box27719_8_gram3_run0_eq : (box27719_8_gram2_left.bind (run row27719Orientation.signs 12 0x613063b9b3a8a386b3a5ba6596a36083a653ba6180616310)) = box27719_8_gram3_run0 := by decide +kernel

private theorem box27719_8_gram3_run : box27719_8_gram2_left.bind (run row27719Orientation.signs 12 0x613063b9b3a8a386b3a5ba6596a36083a653ba6180616310) = box27719_8_gram3_run0 :=
  box27719_8_gram3_run0_eq

def box27719_8_gram3 : Tree 12 := .close 12 0x613063b9b3a8a386b3a5ba6596a36083a653ba6180616310
private theorem box27719_8_gram3_checked : box27719_8_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram3_run (by decide +kernel)

private def box27719_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram2_right.bind (run row27719Orientation.signs 23 0x83608630631063b9b3656083806363b9b3a8b3a5ba6596a3a65386b1ba616310a386a186b1656083a65380616310))).map Grid.toRows)
private def box27719_8_gram4_run0 : Option (Grid 12) := box27719_8_gram4_run0Rows.map Grid.ofRows
private theorem box27719_8_gram4_run0_eq : (box27719_8_gram2_right.bind (run row27719Orientation.signs 23 0x83608630631063b9b3656083806363b9b3a8b3a5ba6596a3a65386b1ba616310a386a186b1656083a65380616310)) = box27719_8_gram4_run0 := by decide +kernel

private theorem box27719_8_gram4_run : box27719_8_gram2_right.bind (run row27719Orientation.signs 23 0x83608630631063b9b3656083806363b9b3a8b3a5ba6596a3a65386b1ba616310a386a186b1656083a65380616310) = box27719_8_gram4_run0 :=
  box27719_8_gram4_run0_eq

def box27719_8_gram4 : Tree 12 := .close 23 0x83608630631063b9b3656083806363b9b3a8b3a5ba6596a3a65386b1ba616310a386a186b1656083a65380616310
private theorem box27719_8_gram4_checked : box27719_8_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram4_run (by decide +kernel)

def box27719_8_gram2 : Tree 12 := .split 8 0xa386a98360836310a386608380616310 1 6 (71693881273668) box27719_8_gram3 box27719_8_gram4
private theorem box27719_8_gram2_checked : box27719_8_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram2_run box27719_8_gram2_left_eq box27719_8_gram2_right_eq box27719_8_gram3_checked box27719_8_gram4_checked

private def box27719_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram1_right.bind (run row27719Orientation.signs 32 0x216021303210b165b065806484b16021216021306120641032106021216021306120321060212160213032105061645160215490216021306120321084b9b265526354b1526150616021b490216082302130632061203210b165b065806150616021213061203210213032102160))).map Grid.toRows)
private def box27719_8_gram5_run0 : Option (Grid 12) := box27719_8_gram5_run0Rows.map Grid.ofRows
private theorem box27719_8_gram5_run0_eq : (box27719_8_gram1_right.bind (run row27719Orientation.signs 32 0x216021303210b165b065806484b16021216021306120641032106021216021306120321060212160213032105061645160215490216021306120321084b9b265526354b1526150616021b490216082302130632061203210b165b065806150616021213061203210213032102160)) = box27719_8_gram5_run0 := by decide +kernel

private def box27719_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram5_run0.bind (run row27719Orientation.signs 23 0x216021303210b165b065806484b16021216021306120641032106021216021306120321060212160213032105061))).map Grid.toRows)
private def box27719_8_gram5_run32 : Option (Grid 12) := box27719_8_gram5_run32Rows.map Grid.ofRows
private theorem box27719_8_gram5_run32_eq : (box27719_8_gram5_run0.bind (run row27719Orientation.signs 23 0x216021303210b165b065806484b16021216021306120641032106021216021306120321060212160213032105061)) = box27719_8_gram5_run32 := by decide +kernel

private theorem box27719_8_gram5_run : box27719_8_gram1_right.bind (run row27719Orientation.signs 55 0x216021303210b165b065806484b16021216021306120641032106021216021306120321060212160213032105061645160215490216021306120321084b9b265526354b1526150616021b490216082302130632061203210b165b065806150616021213061203210213032102160) = box27719_8_gram5_run32 :=
  run_from_eq row27719Orientation.signs 32 23 0x216021303210b165b065806484b16021216021306120641032106021216021306120321060212160213032105061645160215490216021306120321084b9b265526354b1526150616021b490216082302130632061203210b165b065806150616021213061203210213032102160 box27719_8_gram5_run0_eq (box27719_8_gram5_run32_eq)

private def box27719_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram5_run32 0 0 0 6 (81569163365059) false).map Grid.toRows)
private def box27719_8_gram5_left : Option (Grid 12) := box27719_8_gram5_leftRows.map Grid.ofRows
private theorem box27719_8_gram5_left_eq : splitChild? row27719Orientation.signs box27719_8_gram5_run32 0 0 0 6 (81569163365059) false = box27719_8_gram5_left := by decide +kernel

private def box27719_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram5_run32 0 0 0 6 (81569163365059) true).map Grid.toRows)
private def box27719_8_gram5_right : Option (Grid 12) := box27719_8_gram5_rightRows.map Grid.ofRows
private theorem box27719_8_gram5_right_eq : splitChild? row27719Orientation.signs box27719_8_gram5_run32 0 0 0 6 (81569163365059) true = box27719_8_gram5_right := by decide +kernel

private def box27719_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram5_left.bind (run row27719Orientation.signs 10 0xb182b152813282b1b26152618231816021606120))).map Grid.toRows)
private def box27719_8_gram6_run0 : Option (Grid 12) := box27719_8_gram6_run0Rows.map Grid.ofRows
private theorem box27719_8_gram6_run0_eq : (box27719_8_gram5_left.bind (run row27719Orientation.signs 10 0xb182b152813282b1b26152618231816021606120)) = box27719_8_gram6_run0 := by decide +kernel

private theorem box27719_8_gram6_run : box27719_8_gram5_left.bind (run row27719Orientation.signs 10 0xb182b152813282b1b26152618231816021606120) = box27719_8_gram6_run0 :=
  box27719_8_gram6_run0_eq

def box27719_8_gram6 : Tree 12 := .close 10 0xb182b152813282b1b26152618231816021606120
private theorem box27719_8_gram6_checked : box27719_8_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram6_run (by decide +kernel)

private def box27719_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram5_right.bind (run row27719Orientation.signs 32 0xb281b2418241b42184218460b2408240642042a784a6a4868064a2638263a653a47264b140b1823142314031b490846021306420632061204310321043b942a784a6a486a386b165b065a274a263a47284b164b15061b04142314031b321b490846021306320612064104310321043b942a7a486a386b083a263a653a25364b140b1b261b3215321b4908460435021306320612064103210a386b165b0655263a65384b164b140b1b261826152615061b490216021306320612063103210))).map Grid.toRows)
private def box27719_8_gram7_run0 : Option (Grid 12) := box27719_8_gram7_run0Rows.map Grid.ofRows
private theorem box27719_8_gram7_run0_eq : (box27719_8_gram5_right.bind (run row27719Orientation.signs 32 0xb281b2418241b42184218460b2408240642042a784a6a4868064a2638263a653a47264b140b1823142314031b490846021306420632061204310321043b942a784a6a486a386b165b065a274a263a47284b164b15061b04142314031b321b490846021306320612064104310321043b942a7a486a386b083a263a653a25364b140b1b261b3215321b4908460435021306320612064103210a386b165b0655263a65384b164b140b1b261826152615061b490216021306320612063103210)) = box27719_8_gram7_run0 := by decide +kernel

private def box27719_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram7_run0.bind (run row27719Orientation.signs 32 0xb281b2418241b42184218460b2408240642042a784a6a4868064a2638263a653a47264b140b1823142314031b490846021306420632061204310321043b942a784a6a486a386b165b065a274a263a47284b164b15061b04142314031b321b490846021306320612064104310321043b942a7a486a386b083a263a653a253))).map Grid.toRows)
private def box27719_8_gram7_run32 : Option (Grid 12) := box27719_8_gram7_run32Rows.map Grid.ofRows
private theorem box27719_8_gram7_run32_eq : (box27719_8_gram7_run0.bind (run row27719Orientation.signs 32 0xb281b2418241b42184218460b2408240642042a784a6a4868064a2638263a653a47264b140b1823142314031b490846021306420632061204310321043b942a784a6a486a386b165b065a274a263a47284b164b15061b04142314031b321b490846021306320612064104310321043b942a7a486a386b083a263a653a253)) = box27719_8_gram7_run32 := by decide +kernel

private def box27719_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram7_run32.bind (run row27719Orientation.signs 31 0xb281b2418241b42184218460b2408240642042a784a6a4868064a2638263a653a47264b140b1823142314031b490846021306420632061204310321043b9))).map Grid.toRows)
private def box27719_8_gram7_run64 : Option (Grid 12) := box27719_8_gram7_run64Rows.map Grid.ofRows
private theorem box27719_8_gram7_run64_eq : (box27719_8_gram7_run32.bind (run row27719Orientation.signs 31 0xb281b2418241b42184218460b2408240642042a784a6a4868064a2638263a653a47264b140b1823142314031b490846021306420632061204310321043b9)) = box27719_8_gram7_run64 := by decide +kernel

private theorem box27719_8_gram7_run : box27719_8_gram5_right.bind (run row27719Orientation.signs 95 0xb281b2418241b42184218460b2408240642042a784a6a4868064a2638263a653a47264b140b1823142314031b490846021306420632061204310321043b942a784a6a486a386b165b065a274a263a47284b164b15061b04142314031b321b490846021306320612064104310321043b942a7a486a386b083a263a653a25364b140b1b261b3215321b4908460435021306320612064103210a386b165b0655263a65384b164b140b1b261826152615061b490216021306320612063103210) = box27719_8_gram7_run64 :=
  run_from_eq row27719Orientation.signs 32 63 0xb281b2418241b42184218460b2408240642042a784a6a4868064a2638263a653a47264b140b1823142314031b490846021306420632061204310321043b942a784a6a486a386b165b065a274a263a47284b164b15061b04142314031b321b490846021306320612064104310321043b942a7a486a386b083a263a653a25364b140b1b261b3215321b4908460435021306320612064103210a386b165b0655263a65384b164b140b1b261826152615061b490216021306320612063103210 box27719_8_gram7_run0_eq (run_from_eq row27719Orientation.signs 32 31 0xb281b2418241b42184218460b2408240642042a784a6a4868064a2638263a653a47264b140b1823142314031b490846021306420632061204310321043b942a784a6a486a386b165b065a274a263a47284b164b15061b04142314031b321b490846021306320612064104310321043b942a7a486a386b083a263a653a253 box27719_8_gram7_run32_eq (box27719_8_gram7_run64_eq))

def box27719_8_gram7 : Tree 12 := .close 95 0xb281b2418241b42184218460b2408240642042a784a6a4868064a2638263a653a47264b140b1823142314031b490846021306420632061204310321043b942a784a6a486a386b165b065a274a263a47284b164b15061b04142314031b321b490846021306320612064104310321043b942a7a486a386b083a263a653a25364b140b1b261b3215321b4908460435021306320612064103210a386b165b0655263a65384b164b140b1b261826152615061b490216021306320612063103210
private theorem box27719_8_gram7_checked : box27719_8_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram7_run (by decide +kernel)

def box27719_8_gram5 : Tree 12 := .split 55 0x216021303210b165b065806484b16021216021306120641032106021216021306120321060212160213032105061645160215490216021306120321084b9b265526354b1526150616021b490216082302130632061203210b165b065806150616021213061203210213032102160 0 6 (81569163365059) box27719_8_gram6 box27719_8_gram7
private theorem box27719_8_gram5_checked : box27719_8_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram5_run box27719_8_gram5_left_eq box27719_8_gram5_right_eq box27719_8_gram6_checked box27719_8_gram7_checked

def box27719_8_gram1 : Tree 12 := .split 0 0x0 1 6 (116833522949415) box27719_8_gram2 box27719_8_gram5
theorem box27719_8_gram1_checked : box27719_8_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram1_run box27719_8_gram1_left_eq box27719_8_gram1_right_eq box27719_8_gram2_checked box27719_8_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

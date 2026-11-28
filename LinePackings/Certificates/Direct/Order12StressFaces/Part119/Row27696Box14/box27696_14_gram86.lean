module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.Bounds

/-! # Gram checks for row 27696 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram74_right.bind (run row27696Orientation.signs 5 0x82bab39797b6b576b276))).map Grid.toRows)
private def box27696_14_gram86_run0 : Option (Grid 12) := box27696_14_gram86_run0Rows.map Grid.ofRows
private theorem box27696_14_gram86_run0_eq : (box27696_14_gram74_right.bind (run row27696Orientation.signs 5 0x82bab39797b6b576b276)) = box27696_14_gram86_run0 := by decide +kernel

private theorem box27696_14_gram86_run : box27696_14_gram74_right.bind (run row27696Orientation.signs 5 0x82bab39797b6b576b276) = box27696_14_gram86_run0 :=
  box27696_14_gram86_run0_eq

private def box27696_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram86_run0 0 0 7 11 (-78920254015737) false).map Grid.toRows)
private def box27696_14_gram86_left : Option (Grid 12) := box27696_14_gram86_leftRows.map Grid.ofRows
private theorem box27696_14_gram86_left_eq : splitChild? row27696Orientation.signs box27696_14_gram86_run0 0 0 7 11 (-78920254015737) false = box27696_14_gram86_left := by decide +kernel

private def box27696_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram86_run0 0 0 7 11 (-78920254015737) true).map Grid.toRows)
private def box27696_14_gram86_right : Option (Grid 12) := box27696_14_gram86_rightRows.map Grid.ofRows
private theorem box27696_14_gram86_right_eq : splitChild? row27696Orientation.signs box27696_14_gram86_run0 0 0 7 11 (-78920254015737) true = box27696_14_gram86_right := by decide +kernel

private def box27696_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram86_left.bind (run row27696Orientation.signs 8 0x84a7a4b7a4b2a3b873b8a2b742b7b276))).map Grid.toRows)
private def box27696_14_gram87_run0 : Option (Grid 12) := box27696_14_gram87_run0Rows.map Grid.ofRows
private theorem box27696_14_gram87_run0_eq : (box27696_14_gram86_left.bind (run row27696Orientation.signs 8 0x84a7a4b7a4b2a3b873b8a2b742b7b276)) = box27696_14_gram87_run0 := by decide +kernel

private theorem box27696_14_gram87_run : box27696_14_gram86_left.bind (run row27696Orientation.signs 8 0x84a7a4b7a4b2a3b873b8a2b742b7b276) = box27696_14_gram87_run0 :=
  box27696_14_gram87_run0_eq

private def box27696_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram87_run0 0 0 6 7 (86997053395469) false).map Grid.toRows)
private def box27696_14_gram87_left : Option (Grid 12) := box27696_14_gram87_leftRows.map Grid.ofRows
private theorem box27696_14_gram87_left_eq : splitChild? row27696Orientation.signs box27696_14_gram87_run0 0 0 6 7 (86997053395469) false = box27696_14_gram87_left := by decide +kernel

private def box27696_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram87_run0 0 0 6 7 (86997053395469) true).map Grid.toRows)
private def box27696_14_gram87_right : Option (Grid 12) := box27696_14_gram87_rightRows.map Grid.ofRows
private theorem box27696_14_gram87_right_eq : splitChild? row27696Orientation.signs box27696_14_gram87_run0 0 0 6 7 (86997053395469) true = box27696_14_gram87_right := by decide +kernel

private def box27696_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram87_left.bind (run row27696Orientation.signs 15 0x3210213032102130321021303276709440317386438686b743a7649797b6))).map Grid.toRows)
private def box27696_14_gram88_run0 : Option (Grid 12) := box27696_14_gram88_run0Rows.map Grid.ofRows
private theorem box27696_14_gram88_run0_eq : (box27696_14_gram87_left.bind (run row27696Orientation.signs 15 0x3210213032102130321021303276709440317386438686b743a7649797b6)) = box27696_14_gram88_run0 := by decide +kernel

private theorem box27696_14_gram88_run : box27696_14_gram87_left.bind (run row27696Orientation.signs 15 0x3210213032102130321021303276709440317386438686b743a7649797b6) = box27696_14_gram88_run0 :=
  box27696_14_gram88_run0_eq

private def box27696_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram88_run0 0 0 7 11 (-83824642221951) false).map Grid.toRows)
private def box27696_14_gram88_left : Option (Grid 12) := box27696_14_gram88_leftRows.map Grid.ofRows
private theorem box27696_14_gram88_left_eq : splitChild? row27696Orientation.signs box27696_14_gram88_run0 0 0 7 11 (-83824642221951) false = box27696_14_gram88_left := by decide +kernel

private def box27696_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram88_run0 0 0 7 11 (-83824642221951) true).map Grid.toRows)
private def box27696_14_gram88_right : Option (Grid 12) := box27696_14_gram88_rightRows.map Grid.ofRows
private theorem box27696_14_gram88_right_eq : splitChild? row27696Orientation.signs box27696_14_gram88_run0 0 0 7 11 (-83824642221951) true = box27696_14_gram88_right := by decide +kernel

private def box27696_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram88_left.bind (run row27696Orientation.signs 32 0x617464726172716242b1b4902130321032a9a386b1762176b07661a57194a1b2b192b092903163702130b17691a561a571949174a193a1b2b192b07260727162706232702130321091a57094b1849174a19360838072716240312130321032a943a74386a186b17691a5a3956185709470624031213085ba32a9a4b784a7a287a9b695b6b5a6b496a38673864386a186b576927661856083807285baa3b8a8b7a6b786b7a4b764b782b76497b39797b6b276))).map Grid.toRows)
private def box27696_14_gram89_run0 : Option (Grid 12) := box27696_14_gram89_run0Rows.map Grid.ofRows
private theorem box27696_14_gram89_run0_eq : (box27696_14_gram88_left.bind (run row27696Orientation.signs 32 0x617464726172716242b1b4902130321032a9a386b1762176b07661a57194a1b2b192b092903163702130b17691a561a571949174a193a1b2b192b07260727162706232702130321091a57094b1849174a19360838072716240312130321032a943a74386a186b17691a5a3956185709470624031213085ba32a9a4b784a7a287a9b695b6b5a6b496a38673864386a186b576927661856083807285baa3b8a8b7a6b786b7a4b764b782b76497b39797b6b276)) = box27696_14_gram89_run0 := by decide +kernel

private def box27696_14_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram89_run0.bind (run row27696Orientation.signs 32 0x617464726172716242b1b4902130321032a9a386b1762176b07661a57194a1b2b192b092903163702130b17691a561a571949174a193a1b2b192b07260727162706232702130321091a57094b1849174a19360838072716240312130321032a943a74386a186b17691a5a395618570947062))).map Grid.toRows)
private def box27696_14_gram89_run32 : Option (Grid 12) := box27696_14_gram89_run32Rows.map Grid.ofRows
private theorem box27696_14_gram89_run32_eq : (box27696_14_gram89_run0.bind (run row27696Orientation.signs 32 0x617464726172716242b1b4902130321032a9a386b1762176b07661a57194a1b2b192b092903163702130b17691a561a571949174a193a1b2b192b07260727162706232702130321091a57094b1849174a19360838072716240312130321032a943a74386a186b17691a5a395618570947062)) = box27696_14_gram89_run32 := by decide +kernel

private def box27696_14_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram89_run32.bind (run row27696Orientation.signs 25 0x617464726172716242b1b4902130321032a9a386b1762176b07661a57194a1b2b192b092903163702130b17691a561a57194))).map Grid.toRows)
private def box27696_14_gram89_run64 : Option (Grid 12) := box27696_14_gram89_run64Rows.map Grid.ofRows
private theorem box27696_14_gram89_run64_eq : (box27696_14_gram89_run32.bind (run row27696Orientation.signs 25 0x617464726172716242b1b4902130321032a9a386b1762176b07661a57194a1b2b192b092903163702130b17691a561a57194)) = box27696_14_gram89_run64 := by decide +kernel

private theorem box27696_14_gram89_run : box27696_14_gram88_left.bind (run row27696Orientation.signs 89 0x617464726172716242b1b4902130321032a9a386b1762176b07661a57194a1b2b192b092903163702130b17691a561a571949174a193a1b2b192b07260727162706232702130321091a57094b1849174a19360838072716240312130321032a943a74386a186b17691a5a3956185709470624031213085ba32a9a4b784a7a287a9b695b6b5a6b496a38673864386a186b576927661856083807285baa3b8a8b7a6b786b7a4b764b782b76497b39797b6b276) = box27696_14_gram89_run64 :=
  run_from_eq row27696Orientation.signs 32 57 0x617464726172716242b1b4902130321032a9a386b1762176b07661a57194a1b2b192b092903163702130b17691a561a571949174a193a1b2b192b07260727162706232702130321091a57094b1849174a19360838072716240312130321032a943a74386a186b17691a5a3956185709470624031213085ba32a9a4b784a7a287a9b695b6b5a6b496a38673864386a186b576927661856083807285baa3b8a8b7a6b786b7a4b764b782b76497b39797b6b276 box27696_14_gram89_run0_eq (run_from_eq row27696Orientation.signs 32 25 0x617464726172716242b1b4902130321032a9a386b1762176b07661a57194a1b2b192b092903163702130b17691a561a571949174a193a1b2b192b07260727162706232702130321091a57094b1849174a19360838072716240312130321032a943a74386a186b17691a5a395618570947062 box27696_14_gram89_run32_eq (box27696_14_gram89_run64_eq))

def box27696_14_gram89 : Tree 12 := .close 89 0x617464726172716242b1b4902130321032a9a386b1762176b07661a57194a1b2b192b092903163702130b17691a561a571949174a193a1b2b192b07260727162706232702130321091a57094b1849174a19360838072716240312130321032a943a74386a186b17691a5a3956185709470624031213085ba32a9a4b784a7a287a9b695b6b5a6b496a38673864386a186b576927661856083807285baa3b8a8b7a6b786b7a4b764b782b76497b39797b6b276
private theorem box27696_14_gram89_checked : box27696_14_gram89.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram88_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram89_run (by decide +kernel)

private def box27696_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram88_right.bind (run row27696Orientation.signs 28 0x9130907691749074917360727062713070949074608380727062403143a7738670946083807263b9a3b8a8b786b7a4b782b7b39797b6b276))).map Grid.toRows)
private def box27696_14_gram90_run0 : Option (Grid 12) := box27696_14_gram90_run0Rows.map Grid.ofRows
private theorem box27696_14_gram90_run0_eq : (box27696_14_gram88_right.bind (run row27696Orientation.signs 28 0x9130907691749074917360727062713070949074608380727062403143a7738670946083807263b9a3b8a8b786b7a4b782b7b39797b6b276)) = box27696_14_gram90_run0 := by decide +kernel

private theorem box27696_14_gram90_run : box27696_14_gram88_right.bind (run row27696Orientation.signs 28 0x9130907691749074917360727062713070949074608380727062403143a7738670946083807263b9a3b8a8b786b7a4b782b7b39797b6b276) = box27696_14_gram90_run0 :=
  box27696_14_gram90_run0_eq

def box27696_14_gram90 : Tree 12 := .close 28 0x9130907691749074917360727062713070949074608380727062403143a7738670946083807263b9a3b8a8b786b7a4b782b7b39797b6b276
private theorem box27696_14_gram90_checked : box27696_14_gram90.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram88_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram90_run (by decide +kernel)

def box27696_14_gram88 : Tree 12 := .split 15 0x3210213032102130321021303276709440317386438686b743a7649797b6 7 11 (-83824642221951) box27696_14_gram89 box27696_14_gram90
private theorem box27696_14_gram88_checked : box27696_14_gram88.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram87_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram88_run box27696_14_gram88_left_eq box27696_14_gram88_right_eq box27696_14_gram89_checked box27696_14_gram90_checked

private def box27696_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram87_right.bind (run row27696Orientation.signs 26 0xb1766175716221303210617571622130321061753276a9b221303210a287738671869276213075ba86b782b797b6b576b2763276))).map Grid.toRows)
private def box27696_14_gram91_run0 : Option (Grid 12) := box27696_14_gram91_run0Rows.map Grid.ofRows
private theorem box27696_14_gram91_run0_eq : (box27696_14_gram87_right.bind (run row27696Orientation.signs 26 0xb1766175716221303210617571622130321061753276a9b221303210a287738671869276213075ba86b782b797b6b576b2763276)) = box27696_14_gram91_run0 := by decide +kernel

private theorem box27696_14_gram91_run : box27696_14_gram87_right.bind (run row27696Orientation.signs 26 0xb1766175716221303210617571622130321061753276a9b221303210a287738671869276213075ba86b782b797b6b576b2763276) = box27696_14_gram91_run0 :=
  box27696_14_gram91_run0_eq

private def box27696_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram91_run0 0 0 7 11 (-83824642221951) false).map Grid.toRows)
private def box27696_14_gram91_left : Option (Grid 12) := box27696_14_gram91_leftRows.map Grid.ofRows
private theorem box27696_14_gram91_left_eq : splitChild? row27696Orientation.signs box27696_14_gram91_run0 0 0 7 11 (-83824642221951) false = box27696_14_gram91_left := by decide +kernel

private def box27696_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram91_run0 0 0 7 11 (-83824642221951) true).map Grid.toRows)
private def box27696_14_gram91_right : Option (Grid 12) := box27696_14_gram91_rightRows.map Grid.ofRows
private theorem box27696_14_gram91_right_eq : splitChild? row27696Orientation.signs box27696_14_gram91_run0 0 0 7 11 (-83824642221951) true = box27696_14_gram91_right := by decide +kernel

private def box27696_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram91_left.bind (run row27696Orientation.signs 30 0x321021b9b1879174819371622130321032a9a386a395917461727162213063a932a9a287a9b695b6b5a6a38671869276a8b798b7a6b786b782b797b6))).map Grid.toRows)
private def box27696_14_gram92_run0 : Option (Grid 12) := box27696_14_gram92_run0Rows.map Grid.ofRows
private theorem box27696_14_gram92_run0_eq : (box27696_14_gram91_left.bind (run row27696Orientation.signs 30 0x321021b9b1879174819371622130321032a9a386a395917461727162213063a932a9a287a9b695b6b5a6a38671869276a8b798b7a6b786b782b797b6)) = box27696_14_gram92_run0 := by decide +kernel

private theorem box27696_14_gram92_run : box27696_14_gram91_left.bind (run row27696Orientation.signs 30 0x321021b9b1879174819371622130321032a9a386a395917461727162213063a932a9a287a9b695b6b5a6a38671869276a8b798b7a6b786b782b797b6) = box27696_14_gram92_run0 :=
  box27696_14_gram92_run0_eq

def box27696_14_gram92 : Tree 12 := .close 30 0x321021b9b1879174819371622130321032a9a386a395917461727162213063a932a9a287a9b695b6b5a6a38671869276a8b798b7a6b786b782b797b6
private theorem box27696_14_gram92_checked : box27696_14_gram92.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram91_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram92_run (by decide +kernel)

private def box27696_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram91_right.bind (run row27696Orientation.signs 32 0x76212130321021b761a57194a1939173a1b2b19271622130321032a9a287a9b6a3867386927661a59174a1b27162213032a9a3b8a8b7a6b786b7a2b782b7b39797b6b276))).map Grid.toRows)
private def box27696_14_gram93_run0 : Option (Grid 12) := box27696_14_gram93_run0Rows.map Grid.ofRows
private theorem box27696_14_gram93_run0_eq : (box27696_14_gram91_right.bind (run row27696Orientation.signs 32 0x76212130321021b761a57194a1939173a1b2b19271622130321032a9a287a9b6a3867386927661a59174a1b27162213032a9a3b8a8b7a6b786b7a2b782b7b39797b6b276)) = box27696_14_gram93_run0 := by decide +kernel

private def box27696_14_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram93_run0.bind (run row27696Orientation.signs 2 0x76212130))).map Grid.toRows)
private def box27696_14_gram93_run32 : Option (Grid 12) := box27696_14_gram93_run32Rows.map Grid.ofRows
private theorem box27696_14_gram93_run32_eq : (box27696_14_gram93_run0.bind (run row27696Orientation.signs 2 0x76212130)) = box27696_14_gram93_run32 := by decide +kernel

private theorem box27696_14_gram93_run : box27696_14_gram91_right.bind (run row27696Orientation.signs 34 0x76212130321021b761a57194a1939173a1b2b19271622130321032a9a287a9b6a3867386927661a59174a1b27162213032a9a3b8a8b7a6b786b7a2b782b7b39797b6b276) = box27696_14_gram93_run32 :=
  run_from_eq row27696Orientation.signs 32 2 0x76212130321021b761a57194a1939173a1b2b19271622130321032a9a287a9b6a3867386927661a59174a1b27162213032a9a3b8a8b7a6b786b7a2b782b7b39797b6b276 box27696_14_gram93_run0_eq (box27696_14_gram93_run32_eq)

def box27696_14_gram93 : Tree 12 := .close 34 0x76212130321021b761a57194a1939173a1b2b19271622130321032a9a287a9b6a3867386927661a59174a1b27162213032a9a3b8a8b7a6b786b7a2b782b7b39797b6b276
private theorem box27696_14_gram93_checked : box27696_14_gram93.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram91_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram93_run (by decide +kernel)

def box27696_14_gram91 : Tree 12 := .split 26 0xb1766175716221303210617571622130321061753276a9b221303210a287738671869276213075ba86b782b797b6b576b2763276 7 11 (-83824642221951) box27696_14_gram92 box27696_14_gram93
private theorem box27696_14_gram91_checked : box27696_14_gram91.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram87_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram91_run box27696_14_gram91_left_eq box27696_14_gram91_right_eq box27696_14_gram92_checked box27696_14_gram93_checked

def box27696_14_gram87 : Tree 12 := .split 8 0x84a7a4b7a4b2a3b873b8a2b742b7b276 6 7 (86997053395469) box27696_14_gram88 box27696_14_gram91
private theorem box27696_14_gram87_checked : box27696_14_gram87.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram86_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram87_run box27696_14_gram87_left_eq box27696_14_gram87_right_eq box27696_14_gram88_checked box27696_14_gram91_checked

private def box27696_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram86_right.bind (run row27696Orientation.signs 19 0x21303210a3b884a7b37632762130a4b7738632766185709485baa4b873b8a8b786b784b797b6))).map Grid.toRows)
private def box27696_14_gram94_run0 : Option (Grid 12) := box27696_14_gram94_run0Rows.map Grid.ofRows
private theorem box27696_14_gram94_run0_eq : (box27696_14_gram86_right.bind (run row27696Orientation.signs 19 0x21303210a3b884a7b37632762130a4b7738632766185709485baa4b873b8a8b786b784b797b6)) = box27696_14_gram94_run0 := by decide +kernel

private theorem box27696_14_gram94_run : box27696_14_gram86_right.bind (run row27696Orientation.signs 19 0x21303210a3b884a7b37632762130a4b7738632766185709485baa4b873b8a8b786b784b797b6) = box27696_14_gram94_run0 :=
  box27696_14_gram94_run0_eq

private def box27696_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram94_run0 0 0 6 7 (86997053395469) false).map Grid.toRows)
private def box27696_14_gram94_left : Option (Grid 12) := box27696_14_gram94_leftRows.map Grid.ofRows
private theorem box27696_14_gram94_left_eq : splitChild? row27696Orientation.signs box27696_14_gram94_run0 0 0 6 7 (86997053395469) false = box27696_14_gram94_left := by decide +kernel

private def box27696_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram94_run0 0 0 6 7 (86997053395469) true).map Grid.toRows)
private def box27696_14_gram94_right : Option (Grid 12) := box27696_14_gram94_rightRows.map Grid.ofRows
private theorem box27696_14_gram94_right_eq : splitChild? row27696Orientation.signs box27696_14_gram94_run0 0 0 6 7 (86997053395469) true = box27696_14_gram94_right := by decide +kernel

private def box27696_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram94_left.bind (run row27696Orientation.signs 24 0x706360727062637070949074608380726072706240317386438670946083807263b986b782b743a76497b39797b6b276))).map Grid.toRows)
private def box27696_14_gram95_run0 : Option (Grid 12) := box27696_14_gram95_run0Rows.map Grid.ofRows
private theorem box27696_14_gram95_run0_eq : (box27696_14_gram94_left.bind (run row27696Orientation.signs 24 0x706360727062637070949074608380726072706240317386438670946083807263b986b782b743a76497b39797b6b276)) = box27696_14_gram95_run0 := by decide +kernel

private theorem box27696_14_gram95_run : box27696_14_gram94_left.bind (run row27696Orientation.signs 24 0x706360727062637070949074608380726072706240317386438670946083807263b986b782b743a76497b39797b6b276) = box27696_14_gram95_run0 :=
  box27696_14_gram95_run0_eq

def box27696_14_gram95 : Tree 12 := .close 24 0x706360727062637070949074608380726072706240317386438670946083807263b986b782b743a76497b39797b6b276
private theorem box27696_14_gram95_checked : box27696_14_gram95.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram94_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram95_run (by decide +kernel)

private def box27696_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram94_right.bind (run row27696Orientation.signs 32 0x1063637261726072213032102176719470949074917361727162706240312130321073864386327671946083917380727162213086b764b782b743a7649797b67386b27632763210))).map Grid.toRows)
private def box27696_14_gram96_run0 : Option (Grid 12) := box27696_14_gram96_run0Rows.map Grid.ofRows
private theorem box27696_14_gram96_run0_eq : (box27696_14_gram94_right.bind (run row27696Orientation.signs 32 0x1063637261726072213032102176719470949074917361727162706240312130321073864386327671946083917380727162213086b764b782b743a7649797b67386b27632763210)) = box27696_14_gram96_run0 := by decide +kernel

private def box27696_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram96_run0.bind (run row27696Orientation.signs 4 0x1063637261726072))).map Grid.toRows)
private def box27696_14_gram96_run32 : Option (Grid 12) := box27696_14_gram96_run32Rows.map Grid.ofRows
private theorem box27696_14_gram96_run32_eq : (box27696_14_gram96_run0.bind (run row27696Orientation.signs 4 0x1063637261726072)) = box27696_14_gram96_run32 := by decide +kernel

private theorem box27696_14_gram96_run : box27696_14_gram94_right.bind (run row27696Orientation.signs 36 0x1063637261726072213032102176719470949074917361727162706240312130321073864386327671946083917380727162213086b764b782b743a7649797b67386b27632763210) = box27696_14_gram96_run32 :=
  run_from_eq row27696Orientation.signs 32 4 0x1063637261726072213032102176719470949074917361727162706240312130321073864386327671946083917380727162213086b764b782b743a7649797b67386b27632763210 box27696_14_gram96_run0_eq (box27696_14_gram96_run32_eq)

def box27696_14_gram96 : Tree 12 := .close 36 0x1063637261726072213032102176719470949074917361727162706240312130321073864386327671946083917380727162213086b764b782b743a7649797b67386b27632763210
private theorem box27696_14_gram96_checked : box27696_14_gram96.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram94_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram96_run (by decide +kernel)

def box27696_14_gram94 : Tree 12 := .split 19 0x21303210a3b884a7b37632762130a4b7738632766185709485baa4b873b8a8b786b784b797b6 6 7 (86997053395469) box27696_14_gram95 box27696_14_gram96
private theorem box27696_14_gram94_checked : box27696_14_gram94.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram86_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram94_run box27696_14_gram94_left_eq box27696_14_gram94_right_eq box27696_14_gram95_checked box27696_14_gram96_checked

def box27696_14_gram86 : Tree 12 := .split 5 0x82bab39797b6b576b276 7 11 (-78920254015737) box27696_14_gram87 box27696_14_gram94
theorem box27696_14_gram86_checked : box27696_14_gram86.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram86_run box27696_14_gram86_left_eq box27696_14_gram86_right_eq box27696_14_gram87_checked box27696_14_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box15.Bounds

/-! # Gram checks for row 30485 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30485_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram4_right.bind (run row30485Orientation.signs 7 0x21505041a0734072705440515041))).map Grid.toRows)
private def box30485_15_gram38_run0 : Option (Grid 12) := box30485_15_gram38_run0Rows.map Grid.ofRows
private theorem box30485_15_gram38_run0_eq : (box30485_15_gram4_right.bind (run row30485Orientation.signs 7 0x21505041a0734072705440515041)) = box30485_15_gram38_run0 := by decide +kernel

private theorem box30485_15_gram38_run : box30485_15_gram4_right.bind (run row30485Orientation.signs 7 0x21505041a0734072705440515041) = box30485_15_gram38_run0 :=
  box30485_15_gram38_run0_eq

private def box30485_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram38_run0 0 0 5 6 (91152475192719) false).map Grid.toRows)
private def box30485_15_gram38_left : Option (Grid 12) := box30485_15_gram38_leftRows.map Grid.ofRows
private theorem box30485_15_gram38_left_eq : splitChild? row30485Orientation.signs box30485_15_gram38_run0 0 0 5 6 (91152475192719) false = box30485_15_gram38_left := by decide +kernel

private def box30485_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram38_run0 0 0 5 6 (91152475192719) true).map Grid.toRows)
private def box30485_15_gram38_right : Option (Grid 12) := box30485_15_gram38_rightRows.map Grid.ofRows
private theorem box30485_15_gram38_right_eq : splitChild? row30485Orientation.signs box30485_15_gram38_run0 0 0 5 6 (91152475192719) true = box30485_15_gram38_right := by decide +kernel

private def box30485_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram38_left.bind (run row30485Orientation.signs 32 0x5074705440717451405150415470754071202175407550747154215470547451504154707540712042b640a6b4752165a06471546052504154707450215075407120a0b740a67062b05260525041a0b740a6a064b7627062b052605250417620a0b740a6ba607650a0b7a064a054b7627062b0524051b7a9b765b2657065a564506276526052))).map Grid.toRows)
private def box30485_15_gram39_run0 : Option (Grid 12) := box30485_15_gram39_run0Rows.map Grid.ofRows
private theorem box30485_15_gram39_run0_eq : (box30485_15_gram38_left.bind (run row30485Orientation.signs 32 0x5074705440717451405150415470754071202175407550747154215470547451504154707540712042b640a6b4752165a06471546052504154707450215075407120a0b740a67062b05260525041a0b740a6a064b7627062b052605250417620a0b740a6ba607650a0b7a064a054b7627062b0524051b7a9b765b2657065a564506276526052)) = box30485_15_gram39_run0 := by decide +kernel

private def box30485_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram39_run0.bind (run row30485Orientation.signs 32 0x5074705440717451405150415470754071202175407550747154215470547451504154707540712042b640a6b4752165a06471546052504154707450215075407120a0b740a6))).map Grid.toRows)
private def box30485_15_gram39_run32 : Option (Grid 12) := box30485_15_gram39_run32Rows.map Grid.ofRows
private theorem box30485_15_gram39_run32_eq : (box30485_15_gram39_run0.bind (run row30485Orientation.signs 32 0x5074705440717451405150415470754071202175407550747154215470547451504154707540712042b640a6b4752165a06471546052504154707450215075407120a0b740a6)) = box30485_15_gram39_run32 := by decide +kernel

private def box30485_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram39_run32.bind (run row30485Orientation.signs 3 0x507470544071))).map Grid.toRows)
private def box30485_15_gram39_run64 : Option (Grid 12) := box30485_15_gram39_run64Rows.map Grid.ofRows
private theorem box30485_15_gram39_run64_eq : (box30485_15_gram39_run32.bind (run row30485Orientation.signs 3 0x507470544071)) = box30485_15_gram39_run64 := by decide +kernel

private theorem box30485_15_gram39_run : box30485_15_gram38_left.bind (run row30485Orientation.signs 67 0x5074705440717451405150415470754071202175407550747154215470547451504154707540712042b640a6b4752165a06471546052504154707450215075407120a0b740a67062b05260525041a0b740a6a064b7627062b052605250417620a0b740a6ba607650a0b7a064a054b7627062b0524051b7a9b765b2657065a564506276526052) = box30485_15_gram39_run64 :=
  run_from_eq row30485Orientation.signs 32 35 0x5074705440717451405150415470754071202175407550747154215470547451504154707540712042b640a6b4752165a06471546052504154707450215075407120a0b740a67062b05260525041a0b740a6a064b7627062b052605250417620a0b740a6ba607650a0b7a064a054b7627062b0524051b7a9b765b2657065a564506276526052 box30485_15_gram39_run0_eq (run_from_eq row30485Orientation.signs 32 3 0x5074705440717451405150415470754071202175407550747154215470547451504154707540712042b640a6b4752165a06471546052504154707450215075407120a0b740a6 box30485_15_gram39_run32_eq (box30485_15_gram39_run64_eq))

def box30485_15_gram39 : Tree 12 := .close 67 0x5074705440717451405150415470754071202175407550747154215470547451504154707540712042b640a6b4752165a06471546052504154707450215075407120a0b740a67062b05260525041a0b740a6a064b7627062b052605250417620a0b740a6ba607650a0b7a064a054b7627062b0524051b7a9b765b2657065a564506276526052
private theorem box30485_15_gram39_checked : box30485_15_gram39.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box30485_15_gram39_run (by decide +kernel)

private def box30485_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram38_right.bind (run row30485Orientation.signs 7 0xb7a9b7627120b2652165a5647650))).map Grid.toRows)
private def box30485_15_gram40_run0 : Option (Grid 12) := box30485_15_gram40_run0Rows.map Grid.ofRows
private theorem box30485_15_gram40_run0_eq : (box30485_15_gram38_right.bind (run row30485Orientation.signs 7 0xb7a9b7627120b2652165a5647650)) = box30485_15_gram40_run0 := by decide +kernel

private theorem box30485_15_gram40_run : box30485_15_gram38_right.bind (run row30485Orientation.signs 7 0xb7a9b7627120b2652165a5647650) = box30485_15_gram40_run0 :=
  box30485_15_gram40_run0_eq

private def box30485_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram40_run0 0 0 4 5 (78836956046631) false).map Grid.toRows)
private def box30485_15_gram40_left : Option (Grid 12) := box30485_15_gram40_leftRows.map Grid.ofRows
private theorem box30485_15_gram40_left_eq : splitChild? row30485Orientation.signs box30485_15_gram40_run0 0 0 4 5 (78836956046631) false = box30485_15_gram40_left := by decide +kernel

private def box30485_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram40_run0 0 0 4 5 (78836956046631) true).map Grid.toRows)
private def box30485_15_gram40_right : Option (Grid 12) := box30485_15_gram40_rightRows.map Grid.ofRows
private theorem box30485_15_gram40_right_eq : splitChild? row30485Orientation.signs box30485_15_gram40_run0 0 0 4 5 (78836956046631) true = box30485_15_gram40_right := by decide +kernel

private def box30485_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram40_left.bind (run row30485Orientation.signs 32 0x715450425471745170517541712042b6b475216576a461a4a174a154715440725471b7617451712042b6b475216576a461a4a17471547451705175417120a1b7b175715474517051754121507120715470547562504274514051754150412150712076a47054407240525042745175415041712021547054407274515041712042b6b4657154705440727562b47576a4b762745175415041712076a47154705440727451754150417120a15471542154407271ba4265a564a1547054))).map Grid.toRows)
private def box30485_15_gram41_run0 : Option (Grid 12) := box30485_15_gram41_run0Rows.map Grid.ofRows
private theorem box30485_15_gram41_run0_eq : (box30485_15_gram40_left.bind (run row30485Orientation.signs 32 0x715450425471745170517541712042b6b475216576a461a4a174a154715440725471b7617451712042b6b475216576a461a4a17471547451705175417120a1b7b175715474517051754121507120715470547562504274514051754150412150712076a47054407240525042745175415041712021547054407274515041712042b6b4657154705440727562b47576a4b762745175415041712076a47154705440727451754150417120a15471542154407271ba4265a564a1547054)) = box30485_15_gram41_run0 := by decide +kernel

private def box30485_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram41_run0.bind (run row30485Orientation.signs 32 0x715450425471745170517541712042b6b475216576a461a4a174a154715440725471b7617451712042b6b475216576a461a4a17471547451705175417120a1b7b175715474517051754121507120715470547562504274514051754150412150712076a4705440724052504274517541504171202154705440727451))).map Grid.toRows)
private def box30485_15_gram41_run32 : Option (Grid 12) := box30485_15_gram41_run32Rows.map Grid.ofRows
private theorem box30485_15_gram41_run32_eq : (box30485_15_gram41_run0.bind (run row30485Orientation.signs 32 0x715450425471745170517541712042b6b475216576a461a4a174a154715440725471b7617451712042b6b475216576a461a4a17471547451705175417120a1b7b175715474517051754121507120715470547562504274514051754150412150712076a4705440724052504274517541504171202154705440727451)) = box30485_15_gram41_run32 := by decide +kernel

private def box30485_15_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram41_run32.bind (run row30485Orientation.signs 30 0x715450425471745170517541712042b6b475216576a461a4a174a154715440725471b7617451712042b6b475216576a461a4a1747154745170517541))).map Grid.toRows)
private def box30485_15_gram41_run64 : Option (Grid 12) := box30485_15_gram41_run64Rows.map Grid.ofRows
private theorem box30485_15_gram41_run64_eq : (box30485_15_gram41_run32.bind (run row30485Orientation.signs 30 0x715450425471745170517541712042b6b475216576a461a4a174a154715440725471b7617451712042b6b475216576a461a4a1747154745170517541)) = box30485_15_gram41_run64 := by decide +kernel

private theorem box30485_15_gram41_run : box30485_15_gram40_left.bind (run row30485Orientation.signs 94 0x715450425471745170517541712042b6b475216576a461a4a174a154715440725471b7617451712042b6b475216576a461a4a17471547451705175417120a1b7b175715474517051754121507120715470547562504274514051754150412150712076a47054407240525042745175415041712021547054407274515041712042b6b4657154705440727562b47576a4b762745175415041712076a47154705440727451754150417120a15471542154407271ba4265a564a1547054) = box30485_15_gram41_run64 :=
  run_from_eq row30485Orientation.signs 32 62 0x715450425471745170517541712042b6b475216576a461a4a174a154715440725471b7617451712042b6b475216576a461a4a17471547451705175417120a1b7b175715474517051754121507120715470547562504274514051754150412150712076a47054407240525042745175415041712021547054407274515041712042b6b4657154705440727562b47576a4b762745175415041712076a47154705440727451754150417120a15471542154407271ba4265a564a1547054 box30485_15_gram41_run0_eq (run_from_eq row30485Orientation.signs 32 30 0x715450425471745170517541712042b6b475216576a461a4a174a154715440725471b7617451712042b6b475216576a461a4a17471547451705175417120a1b7b175715474517051754121507120715470547562504274514051754150412150712076a4705440724052504274517541504171202154705440727451 box30485_15_gram41_run32_eq (box30485_15_gram41_run64_eq))

private def box30485_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram41_run64 0 0 5 6 (100718907128690) false).map Grid.toRows)
private def box30485_15_gram41_left : Option (Grid 12) := box30485_15_gram41_leftRows.map Grid.ofRows
private theorem box30485_15_gram41_left_eq : splitChild? row30485Orientation.signs box30485_15_gram41_run64 0 0 5 6 (100718907128690) false = box30485_15_gram41_left := by decide +kernel

private def box30485_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram41_run64 0 0 5 6 (100718907128690) true).map Grid.toRows)
private def box30485_15_gram41_right : Option (Grid 12) := box30485_15_gram41_rightRows.map Grid.ofRows
private theorem box30485_15_gram41_right_eq : splitChild? row30485Orientation.signs box30485_15_gram41_run64 0 0 5 6 (100718907128690) true = box30485_15_gram41_right := by decide +kernel

private def box30485_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram41_left.bind (run row30485Orientation.signs 13 0xa574a56454717451754171202165715454717451705175417120))).map Grid.toRows)
private def box30485_15_gram42_run0 : Option (Grid 12) := box30485_15_gram42_run0Rows.map Grid.ofRows
private theorem box30485_15_gram42_run0_eq : (box30485_15_gram41_left.bind (run row30485Orientation.signs 13 0xa574a56454717451754171202165715454717451705175417120)) = box30485_15_gram42_run0 := by decide +kernel

private theorem box30485_15_gram42_run : box30485_15_gram41_left.bind (run row30485Orientation.signs 13 0xa574a56454717451754171202165715454717451705175417120) = box30485_15_gram42_run0 :=
  box30485_15_gram42_run0_eq

def box30485_15_gram42 : Tree 12 := .close 13 0xa574a56454717451754171202165715454717451705175417120
private theorem box30485_15_gram42_checked : box30485_15_gram42.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box30485_15_gram42_run (by decide +kernel)

private def box30485_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram41_right.bind (run row30485Orientation.signs 14 0x7541712074a5216575a461a4a574a174a564a1547562547174517120))).map Grid.toRows)
private def box30485_15_gram43_run0 : Option (Grid 12) := box30485_15_gram43_run0Rows.map Grid.ofRows
private theorem box30485_15_gram43_run0_eq : (box30485_15_gram41_right.bind (run row30485Orientation.signs 14 0x7541712074a5216575a461a4a574a174a564a1547562547174517120)) = box30485_15_gram43_run0 := by decide +kernel

private theorem box30485_15_gram43_run : box30485_15_gram41_right.bind (run row30485Orientation.signs 14 0x7541712074a5216575a461a4a574a174a564a1547562547174517120) = box30485_15_gram43_run0 :=
  box30485_15_gram43_run0_eq

def box30485_15_gram43 : Tree 12 := .close 14 0x7541712074a5216575a461a4a574a174a564a1547562547174517120
private theorem box30485_15_gram43_checked : box30485_15_gram43.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box30485_15_gram43_run (by decide +kernel)

def box30485_15_gram41 : Tree 12 := .split 94 0x715450425471745170517541712042b6b475216576a461a4a174a154715440725471b7617451712042b6b475216576a461a4a17471547451705175417120a1b7b175715474517051754121507120715470547562504274514051754150412150712076a47054407240525042745175415041712021547054407274515041712042b6b4657154705440727562b47576a4b762745175415041712076a47154705440727451754150417120a15471542154407271ba4265a564a1547054 5 6 (100718907128690) box30485_15_gram42 box30485_15_gram43
private theorem box30485_15_gram41_checked : box30485_15_gram41.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box30485_15_gram41_run box30485_15_gram41_left_eq box30485_15_gram41_right_eq box30485_15_gram42_checked box30485_15_gram43_checked

private def box30485_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram40_right.bind (run row30485Orientation.signs 7 0x5470754050747054504240515041))).map Grid.toRows)
private def box30485_15_gram44_run0 : Option (Grid 12) := box30485_15_gram44_run0Rows.map Grid.ofRows
private theorem box30485_15_gram44_run0_eq : (box30485_15_gram40_right.bind (run row30485Orientation.signs 7 0x5470754050747054504240515041)) = box30485_15_gram44_run0 := by decide +kernel

private theorem box30485_15_gram44_run : box30485_15_gram40_right.bind (run row30485Orientation.signs 7 0x5470754050747054504240515041) = box30485_15_gram44_run0 :=
  box30485_15_gram44_run0_eq

def box30485_15_gram44 : Tree 12 := .close 7 0x5470754050747054504240515041
private theorem box30485_15_gram44_checked : box30485_15_gram44.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box30485_15_gram44_run (by decide +kernel)

def box30485_15_gram40 : Tree 12 := .split 7 0xb7a9b7627120b2652165a5647650 4 5 (78836956046631) box30485_15_gram41 box30485_15_gram44
private theorem box30485_15_gram40_checked : box30485_15_gram40.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box30485_15_gram40_run box30485_15_gram40_left_eq box30485_15_gram40_right_eq box30485_15_gram41_checked box30485_15_gram44_checked

def box30485_15_gram38 : Tree 12 := .split 7 0x21505041a0734072705440515041 5 6 (91152475192719) box30485_15_gram39 box30485_15_gram40
theorem box30485_15_gram38_checked : box30485_15_gram38.checkToFrom row30485Orientation.signs (fun _ => false) box30485_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box30485_15_gram38_run box30485_15_gram38_left_eq box30485_15_gram38_right_eq box30485_15_gram39_checked box30485_15_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

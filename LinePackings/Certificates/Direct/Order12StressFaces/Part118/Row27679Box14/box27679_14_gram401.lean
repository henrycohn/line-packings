module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

/-! # Gram checks for row 27679 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_14_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram391_right.bind (run row27679Orientation.signs 6 0x50315341a1877653a8715471))).map Grid.toRows)
private def box27679_14_gram401_run0 : Option (Grid 12) := box27679_14_gram401_run0Rows.map Grid.ofRows
private theorem box27679_14_gram401_run0_eq : (box27679_14_gram391_right.bind (run row27679Orientation.signs 6 0x50315341a1877653a8715471)) = box27679_14_gram401_run0 := by decide +kernel

private theorem box27679_14_gram401_run : box27679_14_gram391_right.bind (run row27679Orientation.signs 6 0x50315341a1877653a8715471) = box27679_14_gram401_run0 :=
  box27679_14_gram401_run0_eq

private def box27679_14_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram401_run0 0 0 3 4 (140686101460199) false).map Grid.toRows)
private def box27679_14_gram401_left : Option (Grid 12) := box27679_14_gram401_leftRows.map Grid.ofRows
private theorem box27679_14_gram401_left_eq : splitChild? row27679Orientation.signs box27679_14_gram401_run0 0 0 3 4 (140686101460199) false = box27679_14_gram401_left := by decide +kernel

private def box27679_14_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram401_run0 0 0 3 4 (140686101460199) true).map Grid.toRows)
private def box27679_14_gram401_right : Option (Grid 12) := box27679_14_gram401_rightRows.map Grid.ofRows
private theorem box27679_14_gram401_right_eq : splitChild? row27679Orientation.signs box27679_14_gram401_run0 0 0 3 4 (140686101460199) true = box27679_14_gram401_right := by decide +kernel

private def box27679_14_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram401_left.bind (run row27679Orientation.signs 32 0x7062768186b960b961a5b684b08481748193984380438671847198318031b49086b984a7a18761a56485b084817481939843b6718671857198318031b490a490984085bab5a984a7a18761a5b0848174b08386538143804375a1b781a971a871a051a49050a984a7a095b174a1747632a971a4903270a695a095a174a091a9719571a4719741703191439043734170414031))).map Grid.toRows)
private def box27679_14_gram402_run0 : Option (Grid 12) := box27679_14_gram402_run0Rows.map Grid.ofRows
private theorem box27679_14_gram402_run0_eq : (box27679_14_gram401_left.bind (run row27679Orientation.signs 32 0x7062768186b960b961a5b684b08481748193984380438671847198318031b49086b984a7a18761a56485b084817481939843b6718671857198318031b490a490984085bab5a984a7a18761a5b0848174b08386538143804375a1b781a971a871a051a49050a984a7a095b174a1747632a971a4903270a695a095a174a091a9719571a4719741703191439043734170414031)) = box27679_14_gram402_run0 := by decide +kernel

private def box27679_14_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram402_run0.bind (run row27679Orientation.signs 32 0x7062768186b960b961a5b684b08481748193984380438671847198318031b49086b984a7a18761a56485b084817481939843b6718671857198318031b490a490984085bab5a984a7a18761a5b0848174b083))).map Grid.toRows)
private def box27679_14_gram402_run32 : Option (Grid 12) := box27679_14_gram402_run32Rows.map Grid.ofRows
private theorem box27679_14_gram402_run32_eq : (box27679_14_gram402_run0.bind (run row27679Orientation.signs 32 0x7062768186b960b961a5b684b08481748193984380438671847198318031b49086b984a7a18761a56485b084817481939843b6718671857198318031b490a490984085bab5a984a7a18761a5b0848174b083)) = box27679_14_gram402_run32 := by decide +kernel

private def box27679_14_gram402_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram402_run32.bind (run row27679Orientation.signs 9 0x7062768186b960b961a5b684b08481748193))).map Grid.toRows)
private def box27679_14_gram402_run64 : Option (Grid 12) := box27679_14_gram402_run64Rows.map Grid.ofRows
private theorem box27679_14_gram402_run64_eq : (box27679_14_gram402_run32.bind (run row27679Orientation.signs 9 0x7062768186b960b961a5b684b08481748193)) = box27679_14_gram402_run64 := by decide +kernel

private theorem box27679_14_gram402_run : box27679_14_gram401_left.bind (run row27679Orientation.signs 73 0x7062768186b960b961a5b684b08481748193984380438671847198318031b49086b984a7a18761a56485b084817481939843b6718671857198318031b490a490984085bab5a984a7a18761a5b0848174b08386538143804375a1b781a971a871a051a49050a984a7a095b174a1747632a971a4903270a695a095a174a091a9719571a4719741703191439043734170414031) = box27679_14_gram402_run64 :=
  run_from_eq row27679Orientation.signs 32 41 0x7062768186b960b961a5b684b08481748193984380438671847198318031b49086b984a7a18761a56485b084817481939843b6718671857198318031b490a490984085bab5a984a7a18761a5b0848174b08386538143804375a1b781a971a871a051a49050a984a7a095b174a1747632a971a4903270a695a095a174a091a9719571a4719741703191439043734170414031 box27679_14_gram402_run0_eq (run_from_eq row27679Orientation.signs 32 9 0x7062768186b960b961a5b684b08481748193984380438671847198318031b49086b984a7a18761a56485b084817481939843b6718671857198318031b490a490984085bab5a984a7a18761a5b0848174b083 box27679_14_gram402_run32_eq (box27679_14_gram402_run64_eq))

def box27679_14_gram402 : Tree 12 := .close 73 0x7062768186b960b961a5b684b08481748193984380438671847198318031b49086b984a7a18761a56485b084817481939843b6718671857198318031b490a490984085bab5a984a7a18761a5b0848174b08386538143804375a1b781a971a871a051a49050a984a7a095b174a1747632a971a4903270a695a095a174a091a9719571a4719741703191439043734170414031
private theorem box27679_14_gram402_checked : box27679_14_gram402.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram401_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram402_run (by decide +kernel)

private def box27679_14_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram401_right.bind (run row27679Orientation.signs 27 0x8174765375a1a471a05150a984a7a174a490a095b174b643a091a9719571a471974150316493b1938073645391439043734153414031))).map Grid.toRows)
private def box27679_14_gram403_run0 : Option (Grid 12) := box27679_14_gram403_run0Rows.map Grid.ofRows
private theorem box27679_14_gram403_run0_eq : (box27679_14_gram401_right.bind (run row27679Orientation.signs 27 0x8174765375a1a471a05150a984a7a174a490a095b174b643a091a9719571a471974150316493b1938073645391439043734153414031)) = box27679_14_gram403_run0 := by decide +kernel

private theorem box27679_14_gram403_run : box27679_14_gram401_right.bind (run row27679Orientation.signs 27 0x8174765375a1a471a05150a984a7a174a490a095b174b643a091a9719571a471974150316493b1938073645391439043734153414031) = box27679_14_gram403_run0 :=
  box27679_14_gram403_run0_eq

private def box27679_14_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram403_run0 0 0 1 7 (-49921675348482) false).map Grid.toRows)
private def box27679_14_gram403_left : Option (Grid 12) := box27679_14_gram403_leftRows.map Grid.ofRows
private theorem box27679_14_gram403_left_eq : splitChild? row27679Orientation.signs box27679_14_gram403_run0 0 0 1 7 (-49921675348482) false = box27679_14_gram403_left := by decide +kernel

private def box27679_14_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram403_run0 0 0 1 7 (-49921675348482) true).map Grid.toRows)
private def box27679_14_gram403_right : Option (Grid 12) := box27679_14_gram403_rightRows.map Grid.ofRows
private theorem box27679_14_gram403_right_eq : splitChild? row27679Orientation.signs box27679_14_gram403_run0 0 0 1 7 (-49921675348482) true = box27679_14_gram403_right := by decide +kernel

private def box27679_14_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram403_left.bind (run row27679Orientation.signs 32 0x1063607276b1b781b140b09661a5a67360727632b6716371a341a490327060b9a09761a5b084a6737653763275a1a091a34153417031b4903270a387a187b084a174a4718471547197417341704180317031a490))).map Grid.toRows)
private def box27679_14_gram404_run0 : Option (Grid 12) := box27679_14_gram404_run0Rows.map Grid.ofRows
private theorem box27679_14_gram404_run0_eq : (box27679_14_gram403_left.bind (run row27679Orientation.signs 32 0x1063607276b1b781b140b09661a5a67360727632b6716371a341a490327060b9a09761a5b084a6737653763275a1a091a34153417031b4903270a387a187b084a174a4718471547197417341704180317031a490)) = box27679_14_gram404_run0 := by decide +kernel

private def box27679_14_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram404_run0.bind (run row27679Orientation.signs 10 0x1063607276b1b781b140b09661a5a67360727632))).map Grid.toRows)
private def box27679_14_gram404_run32 : Option (Grid 12) := box27679_14_gram404_run32Rows.map Grid.ofRows
private theorem box27679_14_gram404_run32_eq : (box27679_14_gram404_run0.bind (run row27679Orientation.signs 10 0x1063607276b1b781b140b09661a5a67360727632)) = box27679_14_gram404_run32 := by decide +kernel

private theorem box27679_14_gram404_run : box27679_14_gram403_left.bind (run row27679Orientation.signs 42 0x1063607276b1b781b140b09661a5a67360727632b6716371a341a490327060b9a09761a5b084a6737653763275a1a091a34153417031b4903270a387a187b084a174a4718471547197417341704180317031a490) = box27679_14_gram404_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0x1063607276b1b781b140b09661a5a67360727632b6716371a341a490327060b9a09761a5b084a6737653763275a1a091a34153417031b4903270a387a187b084a174a4718471547197417341704180317031a490 box27679_14_gram404_run0_eq (box27679_14_gram404_run32_eq)

def box27679_14_gram404 : Tree 12 := .close 42 0x1063607276b1b781b140b09661a5a67360727632b6716371a341a490327060b9a09761a5b084a6737653763275a1a091a34153417031b4903270a387a187b084a174a4718471547197417341704180317031a490
private theorem box27679_14_gram404_checked : box27679_14_gram404.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram403_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram404_run (by decide +kernel)

private def box27679_14_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram403_right.bind (run row27679Orientation.signs 29 0x706260b9b084765375a1b671534180317031b490762060b984a7a18761a5b084a17481748073a6536072b78184715471a341734170417031a490))).map Grid.toRows)
private def box27679_14_gram405_run0 : Option (Grid 12) := box27679_14_gram405_run0Rows.map Grid.ofRows
private theorem box27679_14_gram405_run0_eq : (box27679_14_gram403_right.bind (run row27679Orientation.signs 29 0x706260b9b084765375a1b671534180317031b490762060b984a7a18761a5b084a17481748073a6536072b78184715471a341734170417031a490)) = box27679_14_gram405_run0 := by decide +kernel

private theorem box27679_14_gram405_run : box27679_14_gram403_right.bind (run row27679Orientation.signs 29 0x706260b9b084765375a1b671534180317031b490762060b984a7a18761a5b084a17481748073a6536072b78184715471a341734170417031a490) = box27679_14_gram405_run0 :=
  box27679_14_gram405_run0_eq

def box27679_14_gram405 : Tree 12 := .close 29 0x706260b9b084765375a1b671534180317031b490762060b984a7a18761a5b084a17481748073a6536072b78184715471a341734170417031a490
private theorem box27679_14_gram405_checked : box27679_14_gram405.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram403_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram405_run (by decide +kernel)

def box27679_14_gram403 : Tree 12 := .split 27 0x8174765375a1a471a05150a984a7a174a490a095b174b643a091a9719571a471974150316493b1938073645391439043734153414031 1 7 (-49921675348482) box27679_14_gram404 box27679_14_gram405
private theorem box27679_14_gram403_checked : box27679_14_gram403.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram401_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram403_run box27679_14_gram403_left_eq box27679_14_gram403_right_eq box27679_14_gram404_checked box27679_14_gram405_checked

def box27679_14_gram401 : Tree 12 := .split 6 0x50315341a1877653a8715471 3 4 (140686101460199) box27679_14_gram402 box27679_14_gram403
theorem box27679_14_gram401_checked : box27679_14_gram401.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram391_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram401_run box27679_14_gram401_left_eq box27679_14_gram401_right_eq box27679_14_gram402_checked box27679_14_gram403_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
